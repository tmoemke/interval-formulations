/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a subdivision gate from rational coordinates

Both membership checks are half open. The final rounding is a natural
floor, including on rejected guesses where the position can be less
than the proposed cell origin.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational

structure Cell where
  lo : ℚ
  width : ℚ
  nonneg : 0 ≤ width

noncomputable def Cell.real (c : Cell) : Anchor.Cell :=
  ⟨c.lo,c.width,by exact_mod_cast c.nonneg⟩

def half (c : Cell) (b : Bool) : Cell :=
  ⟨if b then c.lo + c.width/2 else c.lo,c.width/2,div_nonneg c.nonneg (by norm_num)⟩

def follow : Cell → List Bool → Cell
  | c, [] => c
  | c, b :: p => follow (half c b) p

theorem follow_eq (c : Cell) (p : List Bool) :
    (follow c p).real = Subdivision.follow c.real p := by
  induction p generalizing c with
  | nil => rfl
  | cons b p ih =>
    rw [follow,ih]
    cases b <;> simp [Subdivision.follow,half,Cell.real,left,right]

def contains (c : Cell) (v : ℚ) : Prop := c.lo ≤ v ∧ v < c.lo + c.width

instance (c : Cell) (v : ℚ) : Decidable (contains c v) := by
  unfold contains
  infer_instance

theorem contains_eq (c : Cell) (v : ℚ) :
    contains c v ↔ c.real.Contains v := by
  simp [contains,Cell.real,Anchor.Cell.Contains,← Rat.cast_add]

def need (D a d : ℕ) (g : ℚ) (s : Finset ℕ) (c : Cell) :=
  s.Nonempty ∧ 1 < c.width ∧
  (d < a ∨ (D^4 < s.card ∧ g < c.width * 2^a * (s.card:ℚ)^degree D g))

instance (D a d : ℕ) (g : ℚ) (s : Finset ℕ) (c : Cell) :
    Decidable (need D a d g s c) := by
  unfold need
  infer_instance

theorem need_eq (D a d : ℕ) (g : ℚ) (s : Finset ℕ) (c : Cell) :
    need D a d g s c ↔ Subdivision.need D a d g s c.real := by
  unfold need Subdivision.need
  simp only [Cell.real, show 1 < (c.width:ℝ) ↔ 1 < c.width by exact_mod_cast Iff.rfl]
  refine and_congr_right fun _ => and_congr_right fun hw => or_congr Iff.rfl
    (and_congr Iff.rfl ?_)
  rw [power_test D a s.card g c.width hw]
  exact_mod_cast Iff.rfl

def validEnd (D a : ℕ) (g : ℚ) (c : Cell) (p : List Bool) (s t : Finset ℕ) :=
  p ≠ [] ∧ ¬ need D a (p.length-1) g s (follow c p) ∧
    (1 < p.length → need D a (p.dropLast.length-1) g t (follow c p.dropLast))

instance (D a : ℕ) (g : ℚ) (c : Cell) (p : List Bool) (s t : Finset ℕ) :
    Decidable (validEnd D a g c p s t) := by
  unfold validEnd
  infer_instance

theorem validEnd_eq (D a : ℕ) (g : ℚ) (c : Cell) (p : List Bool) (s t : Finset ℕ) :
    validEnd D a g c p s t ↔ Slice.validEnd D a g c.real p s t := by
  simp only [validEnd,Slice.validEnd,need_eq,follow_eq]

def member (c : Cell) (p : List Bool) (s t : Finset ℕ) (j : ℕ) (v : ℚ) :=
  (j ∈ s ↔ contains (follow c p) v) ∧ (j ∈ t ↔ contains (follow c p.dropLast) v)

instance (c : Cell) (p : List Bool) (s t : Finset ℕ) (j : ℕ) (v : ℚ) :
    Decidable (member c p s t j v) := by
  unfold member
  infer_instance

theorem member_eq (c : Cell) (p : List Bool) (s t : Finset ℕ) (j : ℕ) (v : ℚ) :
    member c p s t j v ↔ Slice.gateMember c.real p s t j v := by
  simp only [member,Slice.gateMember,contains_eq,follow_eq]

def refine (c : Cell) (k : ℕ) (v : ℚ) :=
  let step := c.width / 2^k
  c.lo + (⌊(v-c.lo)/step⌋₊:ℚ)*step

theorem refine_eq (c : Cell) (k : ℕ) (v : ℚ) :
    (refine c k v : ℝ) = (refineCell c.real k v).lo := by
  simp only [refine,Cell.real,refineCell,Grid.rounded,Grid.cell,← Scale.Rational.floor_cast]
  push_cast
  rfl

def gate (D a f : ℕ) (g : ℚ) (c : Cell) (p : List Bool) (s t : Finset ℕ)
    (x : ℚ) (i j : ℕ) (v : ℚ) : ℚ :=
  if member c p s t j v ∧ (j = i → validEnd D a g c p s t ∧ i ∈ s ∧
    refine (follow c p) (levels D (f+1-p.length) s) v ≤ x)
  then 1 else 0

theorem gate_eq (D a f : ℕ) (g : ℚ) (c : Cell) (p : List Bool) (s t : Finset ℕ)
    (x : ℚ) (i j : ℕ) (v : ℚ) :
    gate D a f g c p s t x i j v = Slice.gate D a f g c.real p s t x i j v := by
  classical
  unfold gate Slice.gate
  refine if_congr ?_ rfl rfl
  rw [← Rat.cast_le (K:=ℝ),refine_eq,follow_eq,levels_eq,validEnd_eq,member_eq]

end IntervalSums.Anchor.Subdivision.Slice.Rational
