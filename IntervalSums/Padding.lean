/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EdgeTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unused slots in adaptive searches

A script may use a fixed set of slot names even when the number of
actual requests depends on earlier answers. An unused slot requests
`none` and receives a prescribed reply. Strip the unused slots before
looking up a mass. The other replies at unused slots have mass zero.

The large family with padding is used only in the proof. Its equations
follow from those on the smaller family, without new mass variables.
-/
namespace IntervalSums.Flow.Transcript.Padding
open Finset Comparison.Adaptive Classical
noncomputable section

variable {S T D A Q C : Type}

/-- Forget the skipped requests and retain every ordinary request. -/
def strip (r : Record D (Option Q) A) : Record D Q A := fun j =>
  match r j with
  | some (some q,a) => some (q,a)
  | _ => none

def valid (a0 : A) (r : Record D (Option Q) A) : Prop :=
  ∀ j a, r j = some (none,a) → a = a0

def pack (a0 : A) (entry : Record D Q A → C) (zero : C) (r : Record D (Option Q) A) : C :=
  if valid a0 r then entry (strip r) else zero

@[simp] theorem pack_blank (a0 : A) (entry : Record D Q A → C) (zero : C) :
    pack a0 entry zero (blank D (Option Q) A) = entry (blank D Q A) := by
  rw [pack, if_pos (by simp [valid,blank])]
  rfl

private def fill (r : Record D Q A) (x : D → Option A) : Record D (Option Q) A := fun j =>
  match r j with
  | some (q,a) => some (some q,a)
  | none => (x j).map fun a => (none,a)

variable [Fintype D] [DecidableEq D] [finA : Fintype A] [DecidableEq A]

/-- Every deletion of skipped slots leaves a request in the small family.
The alphabet of the ordinary queries need not be finite. -/
def family (U : Finset (Record D Q A)) : Finset (Record D (Option Q) A) :=
  (U ×ˢ (univ : Finset (D → Option A))).image fun p => fill p.1 p.2

@[simp] theorem mem_family {U : Finset (Record D Q A)} {r : Record D (Option Q) A} :
    r ∈ family U ↔ strip r ∈ U := by
  constructor
  · intro h
    obtain ⟨⟨u,x⟩,hp,rfl⟩ := mem_image.mp h
    have hh : strip (fill u x) = u := by
      funext j
      rcases hu : u j with _|⟨q,a⟩
      · cases hx : x j <;> simp [strip,fill,hu,hx]
      · simp [strip,fill,hu]
    rw [hh]
    exact (mem_product.mp hp).1
  intro h
  let x (j : D) := (r j).map Prod.snd
  refine mem_image.mpr ⟨(strip r,x), mem_product.mpr ⟨h,mem_univ _⟩, ?_⟩
  funext j
  rcases hr : r j with _|⟨_|q,a⟩ <;> simp [fill,strip,x,hr]

omit [Fintype D] [finA : Fintype A] [DecidableEq A] in
private theorem valid_update (a0 : A) (r : Record D (Option Q) A) (i : D) (hi : r i = none)
    (q : Option Q) (a : A) :
    valid a0 (Function.update r i (some (q,a))) ↔ valid a0 r ∧ (q = none → a = a0) := by
  constructor
  · intro hv
    constructor
    · intro j b hj
      have hji : j ≠ i := by rintro rfl; rw [hi] at hj; contradiction
      exact hv j b (by rw [Function.update_of_ne hji,hj])
    · rintro rfl
      exact hv i a (by simp)
  rintro ⟨hv,ha⟩ j b hj
  by_cases hji : j = i
  · subst j
    simp at hj
    exact hj.2.symm.trans (ha hj.1)
  exact hv j b (by rwa [Function.update_of_ne hji] at hj)

omit [Fintype D] [finA : Fintype A] [DecidableEq A] in
private theorem strip_update (r : Record D (Option Q) A) (i : D) (hi : r i = none)
    (q : Option Q) (a : A) :
    strip (Function.update r i (some (q,a))) =
      match q with
      | some v => Function.update (strip r) i (some (v,a))
      | none => strip r := by
  funext j
  by_cases hji : j = i
  · subst j
    cases q <;> simp [strip,hi]
  cases q <;> simp [strip,Function.update_of_ne hji]

/-- Enlarge the permitted one-step refinements to all valid mass
identities. The LP only needs to impose its original equations. -/
def table (W : Table C) : Table C where
  mass := W.mass
  nonneg := W.nonneg
  legal c := fun {B} next => ∀ [Fintype B], ∑ a, W.mass (next a) = W.mass c
  marginal _ _ _ _ h := h

theorem allows (a0 : A) {W : Table C} {zero : C} (hz : W.mass zero = 0)
    {entry : Record D Q A → C} {U : Finset (Record D Q A)} (hw : Allows W entry U) :
    Allows (table W) (pack a0 entry zero) (family U) := by
  intro r hr i hi q he inst
  have heq : inst = finA := Subsingleton.elim _ _
  subst inst
  by_cases hv : valid a0 r
  · cases q with
    | none =>
      simp [pack,valid_update _ _ _ hi,hv,strip_update _ _ hi,apply_ite W.mass,hz]
    | some q =>
      have hall (a : A) : Function.update (strip r) i (some (q,a)) ∈ U := by
        simpa [strip_update _ _ hi] using (mem_family.mp (he a))
      have hlegal := hw _ (mem_family.mp hr) i (by simp [strip,hi]) q hall
      simpa [pack,valid_update _ _ _ hi,hv,strip_update _ _ hi] using W.marginal _ _ hlegal
  · simp [pack,valid_update _ _ _ hi,hv,hz]

def layout (a0 : A) (b : Layout S T D A Q C) : Layout S T D A (Option Q) C :=
  ⟨fun t => pack a0 (b.entry t) b.zero, family b.allowed, b.slots, b.zero⟩

variable [Fintype S] [DecidableEq S] [Fintype T]

theorem equations (a0 : A) {b : Layout S T D A Q C} {G : System S T} {W : Table C} {ρ : S → ℝ}
    (h : Equations G W b ρ) : Equations G (table W) (layout a0 b) ρ where
  legal t := allows a0 h.zero (h.legal t)
  zero := h.zero
  nonneg := h.nonneg
  root := h.root
  total := h.total
  noRootSlot := h.noRootSlot
  balance := by
    intro s r hr hs
    have hstrip : supported b s (strip r) := by
      intro j hj
      simp [strip,hs j hj]
    have hb : (if r = blank D (Option Q) A then ρ s else 0) =
        (if strip r = blank D Q A then ρ s else 0) := by
      by_cases hroot : G.root s
      · have he : r = blank D (Option Q) A := by
          funext j
          exact hs j (by simp [layout,h.noRootSlot s hroot])
        subst r
        simp [show strip (blank D (Option Q) A) = blank D Q A from rfl]
      have he : ρ s = 0 := le_antisymm (le_of_not_gt (fun hp => hroot (h.root s hp))) (h.nonneg s)
      simp [he]
    by_cases hv : valid a0 r
    · rw [hb]
      simpa only [atPort,layout,table,pack,if_pos hv] using
        h.balance s (strip r) (mem_family.mp hr) hstrip
    have hn : r ≠ blank D (Option Q) A := by
      rintro rfl
      exact hv (by simp [valid,blank])
    simp [atPort,layout,table,pack,hv,h.zero,hn]

end
end IntervalSums.Flow.Transcript.Padding
