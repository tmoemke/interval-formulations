/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Longest paths with signed arc weights

The table for layer j stores at most one continuation per enumerated
first edge. The next table is shared among all choices at layer j.
Missing continuations are omitted, so a negative score is never
compared with a spurious zero. Ties go to the first listed candidate.
-/

namespace IntervalSums.CutGraph
namespace Longest

variable {V G R : Type} {n : ℕ}

/-- A continuation and its accumulated reward. -/
structure Entry (G R : Type) (n : ℕ) where
  stream : Fin (n+1) → G
  value : R

variable [LinearOrder R]

def best : List (Entry G R n) → Option (Entry G R n)
  | [] => none
  | x :: xs =>
    match best xs with
    | none => some x
    | some y => if y.value ≤ x.value then some x else some y

theorem best_spec (t : List (Entry G R n)) :
    match best t with
    | none => t = []
    | some x => x ∈ t ∧ ∀ y ∈ t, y.value ≤ x.value := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    rw [best]
    cases h : best xs with
    | none =>
      rw [h] at ih
      change xs = [] at ih
      simp [ih]
    | some y =>
      rw [h] at ih
      obtain ⟨hy,hmax⟩ := ih
      dsimp only
      by_cases hle : y.value ≤ x.value
      · rw [if_pos hle]
        refine ⟨List.mem_cons_self,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_rfl
        · exact (hmax _ hz).trans hle
      · rw [if_neg hle]
        refine ⟨List.mem_cons_of_mem _ hy,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact le_of_not_ge hle
        · exact hmax _ hz

theorem best_some {t : List (Entry G R n)} {x : Entry G R n} (h : best t = some x) :
    x ∈ t ∧ ∀ y ∈ t, y.value ≤ x.value := by
  have hs := best_spec t
  rw [h] at hs
  exact hs

theorem best_exists {t : List (Entry G R n)} {y : Entry G R n} (hy : y ∈ t) :
    ∃ x, best t = some x ∧ y.value ≤ x.value := by
  cases h : best t with
  | none =>
    have hs := best_spec t
    rw [h] at hs
    change t = [] at hs
    simp [hs] at hy
  | some x => exact ⟨x,rfl,(best_some h).2 y hy⟩

variable (src dst : G → V)

/-- The Boolean tests include both endpoint restrictions. -/
def Valid (allow : Fin (n+1) → G → Bool) (p : Fin (n+1) → G) : Prop :=
  (∀ j, allow j (p j) = true) ∧
  ∀ i : Fin n, dst (p i.castSucc) = src (p i.succ)

theorem tail_valid {allow : Fin (n+2) → G → Bool} {p : Fin (n+2) → G}
    (h : Valid src dst allow p) :
    Valid src dst (fun j => allow j.succ) (fun j => p j.succ) :=
  ⟨fun j => h.1 j.succ,fun i => h.2 i.succ⟩

theorem cons_valid {allow : Fin (n+2) → G → Bool} {e : G} {p : Fin (n+1) → G}
    (he : allow 0 e = true) (hc : dst e = src (p 0))
    (h : Valid src dst (fun j => allow j.succ) p) :
    Valid src dst allow (Fin.cons e p) := by
  constructor
  · intro j
    cases j using Fin.cases with
    | zero => exact he
    | succ i => simpa only [Fin.cons_succ] using h.1 i
  · intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ] using hc
    | succ i =>
      rw [← Fin.succ_castSucc,Fin.cons_succ,Fin.cons_succ]
      exact h.2 i

variable [DecidableEq V] [AddCommMonoid R]

def compatible (e : G) (t : List (Entry G R n)) :=
  t.filter fun x => dst e = src (x.stream 0)

def prepend (e : G) (r : R) (x : Entry G R n) : Entry G R (n+1) :=
  ⟨Fin.cons e x.stream,r + x.value⟩

def table (edges : List G) :
    (k : ℕ) → (Fin (k+1) → G → Bool) → (Fin (k+1) → G → R) → List (Entry G R k)
  | 0, allow, w => (edges.filter (allow 0)).map fun e => ⟨fun _ => e,w 0 e⟩
  | k+1, allow, w =>
    let t := table edges k (fun j => allow j.succ) (fun j => w j.succ)
    (edges.filter (allow 0)).filterMap fun e =>
      (best (compatible src dst e t)).map (prepend e (w 0 e))

theorem table_length (edges : List G)
    (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → R) :
    (table src dst edges n allow w).length ≤ edges.length := by
  cases n with
  | zero => rw [table,List.length_map]; exact List.length_filter_le _ _
  | succ n =>
    rw [table]
    exact (List.length_filterMap_le _ _).trans (List.length_filter_le _ _)


variable (edges : List G)

/-- Every stored continuation is feasible and carries its exact score. -/
theorem sound (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → R)
    {x : Entry G R n} (hx : x ∈ table src dst edges n allow w) :
    Valid src dst allow x.stream ∧ x.value = ∑ j, w j (x.stream j) := by
  induction n with
  | zero =>
    rw [table] at hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    refine ⟨⟨?_,fun i => Fin.elim0 i⟩,?_⟩
    · intro j
      rw [show j = 0 from Fin.ext (by omega)]
      exact (List.mem_filter.mp he).2
    · simp
  | succ n ih =>
    rw [table] at hx
    obtain ⟨e,he,hx⟩ := List.mem_filterMap.mp hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hm,hc⟩ := List.mem_filter.mp (best_some hy).1
    obtain ⟨hv,hr⟩ := ih _ _ hm
    refine ⟨cons_valid src dst (List.mem_filter.mp he).2 (of_decide_eq_true hc) hv,?_⟩
    simp only [prepend, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hr]

variable [IsOrderedAddMonoid R]

/-- Every legal continuation can be replaced by a stored one with
the same initial edge and a weakly larger score. -/
theorem dominates (enum : ∀ e, e ∈ edges)
    (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → R)
    (p : Fin (n+1) → G) (hp : Valid src dst allow p) :
    ∃ x ∈ table src dst edges n allow w, x.stream 0 = p 0 ∧
      (∑ j, w j (p j)) ≤ x.value := by
  induction n with
  | zero =>
    rw [table]
    refine ⟨⟨fun _ => p 0,w 0 (p 0)⟩,?_,rfl,?_⟩
    · exact List.mem_map.mpr ⟨p 0,List.mem_filter.mpr ⟨enum _,hp.1 _⟩,rfl⟩
    · simp
  | succ n ih =>
    obtain ⟨y,hy,h0,hmax⟩ := ih _ (fun j => w j.succ) _ (tail_valid src dst hp)
    let t := table src dst edges n (fun j => allow j.succ) (fun j => w j.succ)
    have hc : y ∈ compatible src dst (p 0) t := by
      refine List.mem_filter.mpr ⟨hy,decide_eq_true ?_⟩
      rw [h0]
      exact hp.2 0
    obtain ⟨z,hz,hbest⟩ := best_exists hc
    refine ⟨prepend (p 0) (w 0 (p 0)) z,?_,rfl,?_⟩
    · rw [table]
      exact List.mem_filterMap.mpr ⟨p 0,List.mem_filter.mpr ⟨enum _,hp.1 _⟩,
        Option.map_eq_some_iff.mpr ⟨z,hz,rfl⟩⟩
    · rw [Fin.sum_univ_succ]
      exact add_le_add le_rfl (hmax.trans hbest)


/-- Executable interface with explicit local tests. -/
def run (allow : Fin (n+1) → G → Bool) (w : Fin (n+1) → G → R) :
    Option (Fin (n+1) → G) :=
  (best (table src dst edges n allow w)).map Entry.stream

end Longest

namespace Layered
open Longest

variable {V G R : Type} {n : ℕ} (F : Layered V G n)
    [DecidablePred F.start] [DecidablePred F.final] [∀ j, DecidablePred (F.allowed j)]

/-- Both endpoint tests apply at layer zero when n = 0. -/
def permit (j : Fin (n+1)) (e : G) : Bool :=
  decide (F.allowed j e ∧ (j = 0 → F.start e) ∧ (j = Fin.last n → F.final e))

theorem valid_iff (p : Fin (n+1) → G) :
    Valid F.src F.dst F.permit p ↔ F.Legal p := by
  constructor
  · rintro ⟨h,hc⟩
    have hu (j) := of_decide_eq_true (h j)
    exact ⟨(hu 0).2.1 rfl,fun j => (hu j).1,hc,(hu _).2.2 rfl⟩
  · rintro ⟨h0,h,hc,hf⟩
    refine ⟨fun j => decide_eq_true ?_,hc⟩
    exact ⟨h j,fun he => he.symm ▸ h0,fun he => he.symm ▸ hf⟩

variable [DecidableEq V] [LinearOrder R] [AddCommMonoid R]

/-- Deterministic backward recursion, returning none when no path exists. -/
def longest (edges : List G) (w : Fin (n+1) → G → R) :
    Option (Fin (n+1) → G) :=
  run F.src F.dst edges F.permit w

variable [IsOrderedAddMonoid R]

theorem longest_spec (edges : List G) (enum : ∀ e, e ∈ edges) (w : Fin (n+1) → G → R) :
    match F.longest edges w with
    | none => ∀ p, ¬ F.Legal p
    | some p => F.Legal p ∧ ∀ q, F.Legal q → (∑ j, w j (q j)) ≤ ∑ j, w j (p j) := by
  unfold longest run
  cases h : best (table F.src F.dst edges n F.permit w) with
  | none =>
    intro p hp
    obtain ⟨x,hx,_⟩ := dominates F.src F.dst edges enum _ w p ((F.valid_iff p).mpr hp)
    obtain ⟨y,hy,_⟩ := best_exists hx
    rw [h] at hy
    contradiction
  | some x =>
    obtain ⟨hx,hbest⟩ := best_some h
    obtain ⟨hv,hr⟩ := sound F.src F.dst edges _ w hx
    refine ⟨(F.valid_iff _).mp hv,?_⟩
    intro q hq
    obtain ⟨y,hy,_,hmax⟩ := dominates F.src F.dst edges enum _ w q ((F.valid_iff q).mpr hq)
    exact (hmax.trans (hbest y hy)).trans_eq hr

theorem longest_of_legal (edges : List G) (enum : ∀ e, e ∈ edges)
    (w : Fin (n+1) → G → R) {p : Fin (n+1) → G} (hp : F.Legal p) :
    ∃ q, F.longest edges w = some q ∧ F.Legal q ∧
      ∀ r, F.Legal r → (∑ j, w j (r j)) ≤ ∑ j, w j (q j) := by
  have hs := F.longest_spec edges enum w
  cases h : F.longest edges w with
  | none =>
    rw [h] at hs
    exact (hs p hp).elim
  | some q =>
    rw [h] at hs
    exact ⟨q,rfl,hs⟩

/-- Specification for executable Boolean tests on a given layered graph. -/
def Checks (allow : Fin (n+1) → G → Bool) : Prop :=
  ∀ j e, allow j e = true ↔
    F.allowed j e ∧ (j = 0 → F.start e) ∧ (j = Fin.last n → F.final e)

omit [DecidablePred F.start] [DecidablePred F.final] [∀ j, DecidablePred (F.allowed j)] in
/-- A common positive scaling converts real local rewards into integers.
Only usable edges need a correct integer representation. -/
theorem run_integer (edges : List G) (enum : ∀ e, e ∈ edges)
    (allow : Fin (n+1) → G → Bool) (ht : F.Checks allow)
    (w : Fin (n+1) → G → ℝ) (score : Fin (n+1) → G → ℤ)
    (k : ℝ) (hk : 0 < k)
    (encode : ∀ j e, allow j e = true → (score j e : ℝ) = k * w j e)
    {p : Fin (n+1) → G} (hp : F.Legal p) :
    ∃ q, run F.src F.dst edges allow score = some q ∧ F.Legal q ∧
      ∀ r, F.Legal r → (∑ j, w j (r j)) ≤ ∑ j, w j (q j) := by
  classical
  have he : allow = F.permit := by
    funext j e
    exact Bool.eq_iff_iff.mpr ((ht j e).trans (by rw [permit, decide_eq_true_iff]))
  have total (r : Fin (n+1) → G) (hr : F.Legal r) :
      ((∑ j, score j (r j) : ℤ) : ℝ) = k * ∑ j, w j (r j) := by
    rw [Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      encode _ _ (by rw [he]; exact ((F.valid_iff r).mpr hr).1 j)
  obtain ⟨q,hq,hlegal,hmax⟩ := F.longest_of_legal edges enum score hp
  refine ⟨q,by rw [he]; exact hq,hlegal,fun r hr => ?_⟩
  apply le_of_mul_le_mul_left _ hk
  rw [← total r hr, ← total q hlegal]
  exact Int.cast_le.mpr (hmax _ hr)

end Layered


/-! ## Enumerating all transitions from the original graph -/

namespace Enumeration
open CutLocal
variable {G C A : Type} [DecidableEq C]

def assignments (values : List A) (d : A) : List C → List (C → A)
  | [] => [fun _ => d]
  | c :: cs =>
    let ys := assignments values d cs
    values.flatMap fun a => ys.map fun f i => if i = c then a else f i

theorem assignments_length (values : List A) (d : A) (cs : List C) :
    (assignments values d cs).length = values.length ^ cs.length := by
  induction cs with
  | nil => simp [assignments]
  | cons c cs ih =>
    simp only [assignments, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, ih, List.length_cons, pow_succ']

theorem assignments_complete {values : List A} (enum : ∀ a, a ∈ values)
    (d : A) (cs : List C) (f : C → A) :
    ∃ g ∈ assignments values d cs, ∀ i ∈ cs, g i = f i := by
  induction cs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons c cs ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨fun i => if i = c then f c else g i,?_,?_⟩
    · rw [assignments]
      exact List.mem_flatMap.mpr ⟨_,enum (f c),List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    · intro i hi
      dsimp only
      split
      · next he => rw [he]
      · next he => exact h i ((List.mem_cons.mp hi).resolve_left he)

def states (N B : ℕ) (cs : List C) : List (State C N B) :=
  assignments ((List.finRange (N+1)) ×ˢ (List.finRange (2^B)))
    (⟨0,by omega⟩,⟨0,by positivity⟩) cs

def edges (N B : ℕ) (cs : List C) (gs : List G) : List (Edge G C N B) :=
  let qs := states N B cs
  gs ×ˢ (qs ×ˢ qs)

theorem edges_length (N B : ℕ) (cs : List C) (gs : List G) :
    (edges N B cs gs).length = gs.length * (((N+1)*2^B)^cs.length)^2 := by
  simp only [edges, states, List.length_product, assignments_length, List.length_finRange, sq]

theorem states_complete {N B : ℕ} {cs : List C} (enum : ∀ c, c ∈ cs)
    (s : State C N B) : s ∈ states N B cs := by
  unfold states
  have ha (a : Fin (N+1) × Fin (2^B)) :
      a ∈ (List.finRange (N+1)) ×ˢ (List.finRange (2^B)) :=
    List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  obtain ⟨g,hg,h⟩ := assignments_complete ha (⟨0,by omega⟩,⟨0,by positivity⟩) cs s
  exact (show g = s from funext fun i => h i (enum i)) ▸ hg

theorem edges_complete (N B : ℕ) {cs : List C} {gs : List G}
    (hc : ∀ c, c ∈ cs) (hg : ∀ g, g ∈ gs) (e : Edge G C N B) :
    e ∈ edges N B cs gs :=
  List.mem_product.mpr ⟨hg _,List.mem_product.mpr ⟨states_complete hc _,states_complete hc _⟩⟩

end Enumeration

namespace Base
open CutLocal

variable {V G Y C I D A : Type} {n h l B : ℕ} [Fintype C]
    {M : CutFormulation.Instance Y C I D A n h l} (P : Base M V G)

/-- Compute the expanded feasibility test from the input graph test
and the increment function. No test on the accuracy of the lists occurs. -/
def checkExpansion (B : ℕ) (check : Fin (n+1) → G → Bool)
    (j : Fin (n+1)) (e : Edge G C (M.g n) B) : Bool :=
  check j e.1 && Fin.cases
    (decide (e.2.1 = e.2.2 ∧ ∀ c, (e.2.2 c).1.val = 0))
    (fun i => decide (∀ c, (e.2.2 c).1.val = (e.2.1 c).1.val + P.inc i e.1 c)) j

theorem checkExpansion_spec (B : ℕ) {check : Fin (n+1) → G → Bool}
    (hc : P.graph.Checks check) : (P.expand B).Checks (P.checkExpansion B check) := by
  intro j e
  cases j using Fin.cases with
  | zero =>
    simp only [checkExpansion, Bool.and_eq_true, Fin.cases_zero, decide_eq_true_iff, hc _ _,
      expand, update, true_implies, and_true]
    tauto
  | succ i =>
    simp only [checkExpansion, Bool.and_eq_true, Fin.cases_succ, decide_eq_true_iff, hc _ _,
      expand, update, Fin.succ_ne_zero, false_implies, true_and]
    tauto

/-- Enumerate the expanded edges, construct the tests and solve the
integer-weighted instance. Only the original lists and tests and a
function giving the scaled reward on each expanded arc are inputs. -/
def runInteger [DecidableEq V] [DecidableEq C] (B : ℕ) (cs : List C) (gs : List G)
    (check : Fin (n+1) → G → Bool) (score : Fin (n+1) → Edge G C (M.g n) B → ℤ) :
    Option (Fin (n+1) → Edge G C (M.g n) B) :=
  Longest.run (P.expand B).src (P.expand B).dst (Enumeration.edges (M.g n) B cs gs)
    (P.checkExpansion B check) score

end Base

/-! ## The signed objective on the counter graph -/

namespace Base
open CutLocal CutPaths CutVector Mixed
noncomputable section

variable {V G Y C I D A : Type} {n h l B : ℕ}
    [Fintype C] [Fintype I] [Fintype D]
    (M : CutFormulation.Instance Y C I D A n h l)

/-- Signed local score with the penalty for all failed tests on the arc. -/
def reward (T : Tables C I) (label : D → G → A) (w : D → ℝ)
    (f : Fin (n+1) → G → ℝ) (j : Fin (n+1)) (e : Edge G C (M.g n) B) : ℝ :=
  CutVector.value w (f j e.1) (scoreAt M T label j.val e.1 e.2.2) -
    price M T (alpha M.query w) j.val e.2.1 e.2.2

variable {M} (P : Base M V G)

/-- This specializes the recurrence to real weights and abstract local
predicates. The recurrence itself accepts explicit decision procedures. -/
def signedPath (B : ℕ) (T : Tables C I) (label : D → G → A) (w : D → ℝ)
    (f : Fin (n+1) → G → ℝ) (edges : List (Edge G C (M.g n) B)) :
    Option (Fin (n+1) → Edge G C (M.g n) B) := by
  classical
  exact (P.expand B).longest edges (reward M T label w f)

theorem reward_sum (T : Tables C I) (label : D → G → A) (harc : ReadsArc M P.arc label)
    (w : D → ℝ) (cost : Y → ℝ) (f : Fin (n+1) → G → ℝ)
    (hf : ∀ y, ∑ j, f j (P.arc y j) = cost y) (x : Expanded Y C n B) :
    M.penalized T cost w x = ∑ j, reward M T label w f j (transition M P.arc x j) :=
  penalized_eq M T P.arc label harc w cost f hf x

theorem signedPath_best [Nonempty Y] (B : ℕ) (T : Tables C I) (label : D → G → A)
    (harc : ReadsArc M P.arc label) (w : D → ℝ) (cost : Y → ℝ)
    (f : Fin (n+1) → G → ℝ) (hf : ∀ y, ∑ j, f j (P.arc y j) = cost y)
    (edges : List (Edge G C (M.g n) B)) (enum : ∀ e, e ∈ edges) :
    ∃ x : Expanded Y C n B,
      P.signedPath B T label w f edges = some (transition M P.arc x) ∧
      ∀ z : Expanded Y C n B, M.penalized T cost w z ≤ M.penalized T cost w x := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y›
  let x₀ : Expanded Y C n B := (y,fun _ _ => ⟨0,by positivity⟩)
  obtain ⟨q,hq,hlegal,hmax⟩ :=
    (P.expand B).longest_of_legal edges enum (reward M T label w f) (P.legal_transition x₀)
  obtain ⟨x,rfl⟩ := (P.legal_iff B q).mp hlegal
  refine ⟨x,hq,fun z => ?_⟩
  rw [P.reward_sum T label harc w cost f hf z, P.reward_sum T label harc w cost f hf x]
  exact hmax _ (P.legal_transition z)

/-- The tables are independent of the exact additive path cost. Every
complete enumeration returns a path with the signed additive guarantee. -/
theorem signed_longest [Nonempty Y] [Nonempty C] [Nonempty I]
    (label : D → G → A) (harc : ReadsArc M P.arc label)
    (w : D → ℝ) {ε : ℝ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4) :
    let B := bits (Fintype.card I) (Fintype.card C) h l (ε / 4)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ (cost : Y → ℝ) (f : Fin (n+1) → G → ℝ),
        (∀ y, ∑ j, f j (P.arc y j) = cost y) →
        ∀ edges : List (Edge G C (M.g n) B), (∀ e, e ∈ edges) →
        ∃ x : Expanded Y C n B,
          P.signedPath B T label w f edges = some (transition M P.arc x) ∧
          ∀ y, CutVector.value w (cost y) (M.actual y) - ε * mass w ≤
            CutVector.value w (cost x.1) (M.actual x.1) := by
  intro B
  obtain ⟨T,ht,hbest⟩ := M.signed w hε hl
  refine ⟨T,ht,?_⟩
  intro cost f hf edges enum
  obtain ⟨x,hx,hopt⟩ := P.signedPath_best B T label harc w cost f hf edges enum
  exact ⟨x,hx,hbest cost x hopt⟩

/-- The executable recurrence on an enumerated transition graph has
the same guarantee when the tests and the scaled rewards are exact. -/
theorem signed_longest_integer [DecidableEq V] [DecidableEq C]
    [Nonempty Y] [Nonempty C] [Nonempty I]
    (label : D → G → A) (harc : ReadsArc M P.arc label)
    (w : D → ℝ) {ε : ℝ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4) :
    let B := bits (Fintype.card I) (Fintype.card C) h l (ε / 4)
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ (cost : Y → ℝ) (f : Fin (n+1) → G → ℝ),
        (∀ y, ∑ j, f j (P.arc y j) = cost y) →
        ∀ (cs : List C) (gs : List G), (∀ c, c ∈ cs) → (∀ g, g ∈ gs) →
        ∀ check, P.graph.Checks check →
        ∀ (score : Fin (n+1) → Edge G C (M.g n) B → ℤ) (k : ℝ), 0 < k →
          (∀ j e, P.checkExpansion B check j e = true →
            (score j e : ℝ) = k * reward M T label w f j e) →
          ∃ x : Expanded Y C n B,
            P.runInteger B cs gs check score = some (transition M P.arc x) ∧
            ∀ y, CutVector.value w (cost y) (M.actual y) - ε * mass w ≤
              CutVector.value w (cost x.1) (M.actual x.1) := by
  intro B
  obtain ⟨T,ht,hbest⟩ := M.signed w hε hl
  refine ⟨T,ht,?_⟩
  intro cost f hf cs gs hcs hgs check hc score k hk he
  obtain ⟨y⟩ := ‹Nonempty Y›
  let x₀ : Expanded Y C n B := (y,fun _ _ => ⟨0,by positivity⟩)
  obtain ⟨q,hq,hlegal,hmax⟩ :=
    (P.expand B).run_integer _ (Enumeration.edges_complete _ _ hcs hgs)
      _ (P.checkExpansion_spec B hc) _ score k hk he (P.legal_transition x₀)
  obtain ⟨x,rfl⟩ := (P.legal_iff B q).mp hlegal
  refine ⟨x,hq,hbest cost x (fun z => ?_)⟩
  rw [P.reward_sum T label harc w cost f hf z, P.reward_sum T label harc w cost f hf x]
  exact hmax _ (P.legal_transition z)

end
end Base
end IntervalSums.CutGraph
