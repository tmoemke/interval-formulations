/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Activation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Edge conservation imposed before the script is chosen

A state specifies which slots it can carry. The equations refer only to
records in the prespecified family, with no numerical threshold or tape
as an index. The script below is chosen after all masses have been fixed.
The same slot names are used on both sides of each edge.
-/
namespace IntervalSums.Flow.Transcript
open System Finset Comparison.Adaptive Classical
noncomputable section

variable {S T C D A Q : Type} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
    [Nonempty A] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (G : System S T) (W : Table C)

structure Layout (S T D A Q C : Type) where
  entry : T → Record D Q A → C
  allowed : Finset (Record D Q A)
  slots : S → Finset D
  zero : C

variable (b : Layout S T D A Q C)

def supported (s : S) (r : Record D Q A) := ∀ j ∉ b.slots s, r j = none

def atPort (s : S) (r : Record D Q A) (t : T) (i : Port) :=
  if G.port t i = some s then W.mass (b.entry t r) else 0

def blank (D Q A : Type) : Record D Q A := fun _ => none

structure Equations (ρ : S → ℝ) : Prop where
  legal : ∀ t, Allows W (b.entry t) b.allowed
  zero : W.mass b.zero = 0
  nonneg : ∀ s, 0 ≤ ρ s
  root : ∀ s, 0 < ρ s → G.root s
  total : ∑ s, ρ s = 1
  noRootSlot : ∀ s, G.root s → b.slots s = ∅
  balance : ∀ s, ∀ r ∈ b.allowed, supported b s r →
    (∑ t, atPort G W b s r t .source) =
      (if r = blank D Q A then ρ s else 0) +
      ∑ t, (atPort G W b s r t .left + atPort G W b s r t .right)

def portSlots (t : T) (i : Port) := ((G.port t i).map b.slots).getD ∅

def views : Views T D A (D → Option A) := masked (portSlots G b)

def mask (s : S) (x : D → A) (j : D) : Option A :=
  if j ∈ b.slots s then some (x j) else none

def allowedPlan (f : T → (D → A) → D → Q) (dep : T → D → D → Prop)
    (time : T → D → ℕ) : Plan T D A Q C :=
  ⟨b.entry,fun _ => b.allowed,dep,time,f,portSlots G b⟩

/-- All tuples incident with a state agree on the probes they read there. -/
structure Choice where
  f : T → (D → A) → D → Q
  dep : T → D → D → Prop
  time : T → D → ℕ
  edge : S → (D → A) → D → Q
  causal : ∀ t, CausalRel (dep t) (f t)
  decreases : ∀ t i j, dep t i j → time t j < time t i
  covered : ∀ t r x, record (f t) r x ∈ b.allowed
  closed : ∀ t i, ClosedRel (dep t) (portSlots G b t i)
  shared : ∀ t i s, G.port t i = some s → ∀ x,
    record (f t) (b.slots s) x = record (edge s) (b.slots s) x
  included : ∀ s x, record (edge s) (b.slots s) x ∈ b.allowed
  determined : ∀ s x y, (∀ j ∈ b.slots s, x j = y j) →
    record (edge s) (b.slots s) x = record (edge s) (b.slots s) y

variable {G W b} {ρ : S → ℝ}
namespace Choice
variable (q : Choice G b)

def plan := allowedPlan G b q.f q.dep q.time

omit [Fintype A] [Nonempty A] [DecidableEq T] in
theorem legal (r : Equations G W b ρ) : Legal (views G b) W q.plan :=
  ⟨r.legal,q.causal,q.decreases,q.covered,q.closed,masked_identifies _⟩

def initial (ρ : S → ℝ) (s : S × (D → Option A)) :=
  if s.2 = fun _ => none then ρ s.1 else 0

open Classical in
def edgeEntry (t : T) (i : Port) (r : S × (D → Option A)) :=
  if G.port t i = some r.1 then
    if hx : ∃ x, mask b r.1 x = r.2 then
      b.entry t (record (q.edge r.1) (b.slots r.1) hx.choose)
    else b.zero
  else b.zero

omit [Nonempty A] [Fintype S] [Fintype T] [DecidableEq T] in
theorem present (t : T) (i : Port) (s : S) (hs : G.port t i = some s) (x : D → A) :
    q.edgeEntry t i (s,views G b t i x) =
      b.entry t (record (q.f t) (portSlots G b t i) x) := by
  have he : portSlots G b t i = b.slots s := by simp [portSlots,hs]
  have hv : views G b t i x = mask b s x := by funext j; simp only [views,masked,he,mask]
  have hx : ∃ y, mask b s y = mask b s x := ⟨x,rfl⟩
  rw [hv,he,q.shared t i s hs x]
  dsimp only [edgeEntry]
  rw [if_pos hs,dif_pos hx]
  congr 1
  refine q.determined _ _ _ fun j hj => ?_
  simpa [mask,hj] using congrFun hx.choose_spec j

omit [Nonempty A] [DecidableEq T] in
theorem absent (r : Equations G W b ρ) (t : T) (i : Port) (s : S × (D → Option A))
    (hf : ¬ ∃ x, (expand G (views G b)).port (t,x) i = some s) :
    W.mass (q.edgeEntry t i s) = 0 := by
  unfold edgeEntry
  split_ifs with h hx
  · obtain ⟨x,hx⟩ := hx
    apply False.elim
    apply hf
    refine ⟨x,?_⟩
    rw [port,h,Option.map_some]
    have hv : views G b t i x = mask b s.1 x := by funext j; simp [views,masked,portSlots,h,mask]
    rw [hv,hx]
  · exact r.zero
  · exact r.zero

omit [Nonempty A] [DecidableEq T] in
theorem consistent (r : Equations G W b ρ) (s : S) (x : D → A) (t : T) (i : Port) :
    W.mass (q.edgeEntry t i (s,mask b s x)) =
      atPort G W b s (record (q.edge s) (b.slots s) x) t i := by
  by_cases h : G.port t i = some s
  · have he : portSlots G b t i = b.slots s := by simp [portSlots,h]
    have hv : views G b t i x = mask b s x := by funext j; simp only [views,masked,he,mask]
    rw [← hv,q.present _ _ _ h,he,q.shared t i s h x,atPort,if_pos h]
  · simp [edgeEntry,atPort,h,r.zero]

def balanced (r : Equations G W b ρ) : Balance G (views G b) W q.plan where
  edge := q.edgeEntry
  initial := initial ρ
  root_nonneg := by
    rintro ⟨s,v⟩
    unfold initial
    split
    · exact r.nonneg _
    · exact le_rfl
  root_support := by
    rintro ⟨s,v⟩ h
    unfold initial at h
    split at h
    · exact r.root _ h
    · exact (lt_irrefl _ h).elim
  root_total := by
    rw [Fintype.sum_prod_type]
    simpa [initial] using r.total
  present := q.present
  absent := q.absent r
  balance := by
    rintro ⟨s,v⟩
    by_cases h : ∃ x, mask b s x = v
    · obtain ⟨x,rfl⟩ := h
      have hb : record (q.edge s) (b.slots s) x = blank D Q A ↔
          mask b s x = fun _ => none := by simp [funext_iff,record,blank,mask]
      have hs : supported b s (record (q.edge s) (b.slots s) x) :=
        fun j hj => by simp [record,hj]
      simp_rw [q.consistent r s x]
      rw [r.balance _ _ (q.included s x) hs]
      simp only [initial,hb]
    · have he (t : T) (i : Port) : W.mass (q.edgeEntry t i (s,v)) = 0 := by
        simp [edgeEntry,h,r.zero]
      have hv : initial ρ (s,v) = 0 := by
        unfold initial
        split
        case isFalse => rfl
        rename_i hv
        change v = (fun _ => none) at hv
        subst v
        by_cases hs : b.slots s = ∅
        · exact False.elim <| h ⟨fun _ => Classical.arbitrary A, by funext j; simp [mask,hs]⟩
        · have : ρ s = 0 := by
            by_contra hn
            have hh := r.root s (lt_of_le_of_ne (r.nonneg s) (Ne.symm hn))
            exact hs (r.noRootSlot s hh)
          exact this
      simp [he,hv]


omit [Nonempty A] in
theorem initial_push (ρ : S → ℝ) :
    push Prod.fst (initial (A := A) (D := D) ρ) = ρ := by
  ext s
  simp [push,initial,sum_filter,Fintype.sum_prod_type]

/-- Every legal choice gives a distribution of complete transcripts and
preserves the original tuple and root masses on erasing the answers. -/
theorem realize (r : Equations G W b ρ) :
    ∃ L, (expand G (views G b)).Realizes L (initial ρ)
        (fun z => W.mass (full q.plan z)) ∧
      G.Realizes (L.map (Tree.map Prod.fst)) ρ (fun t => W.mass (b.entry t (blank D Q A))) := by
  have hh := glue (q.legal r) (q.balanced r)
  change ∃ L, _ ∧ G.Realizes _ (push Prod.fst (initial (A := A) (D := D) ρ)) _ at hh
  rw [initial_push] at hh
  exact hh

end Choice
end
end IntervalSums.Flow.Transcript
