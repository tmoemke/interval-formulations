/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational support and exact local answers
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Comparison.Pivot.Band
variable {n a D d f : ℕ} {S : Finset ℚ} {S' : Finset ℝ}

instance decideAligned (f D i : ℕ) (p : List Bool) (s : Finset ℕ)
    (fine : Bool) (l m : ℕ) : Decidable (aligned f D i p s fine l m) := by
  unfold aligned
  split <;> infer_instance

def check (v : Guess n S) (a D : ℕ) (g : ℚ) (c : Cell)
    (i : Fin (perfect a).size) (u : LeafName (perfect a).size D f) : Prop :=
  let p := u.path
  let s := readCell v (follow c p)
  let t := readCell v (follow c p.dropLast)
  let j := (perfect a).orderAt 0 i
  j ∈ s ∧ validEnd D a g c p s t ∧ aligned f D j p s u.fine u.first u.n

instance (v : Guess n S) (a D : ℕ) (g : ℚ) (c : Cell)
    (i : Fin (perfect a).size) (u : LeafName (perfect a).size D f) :
    Decidable (check v a D g c i u) := by
  unfold check
  dsimp only
  infer_instance

theorem check_eq (hS : S.image (fun r : ℚ => (r:ℝ)) = S') {v : Guess n S}
    {w : Slice.Guess n S'} (hv : HEq v w) (a D : ℕ) (g : ℚ) (c : Cell)
    (i : Fin (perfect a).size) (u : LeafName (perfect a).size D f) :
    check v a D g c i u ↔ Checks a D g c.real (Slice.readCell w) i u := by
  simp only [check,Checks,validEnd_eq,Slice.validEnd,readCell_eq hS hv,follow_eq]

def raw (c : Cell) (k d : ℕ) (v : ℚ) : Comparison.Number d :=
  ⟨min ⌊(v-c.lo)/(c.width/2^k)⌋₊ (2^d-1),by have := Nat.two_pow_pos d; omega⟩

theorem raw_eq (c : Cell) (k d : ℕ) (v : ℚ) :
    raw c k d v = Subdivision.raw c.real k d v := by
  apply Fin.ext
  simp only [raw,Subdivision.raw,Cell.real,Grid.cell,← Scale.Rational.floor_cast]
  push_cast
  rfl

end IntervalSums.Anchor.Subdivision.Slice.Rational

