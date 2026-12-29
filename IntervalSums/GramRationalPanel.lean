/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalName
public import IntervalSums.GramRationalBatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a bounded panel test from its rational root cell
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Panel
open Finset Comparison.Pivot.Band Signed.Gram Flow.TreeGram.Automaton Decorated

variable {a D d f : ℕ} (u : Marking a D d f) (c : Cell)

def sites : Finset ℚ :=
  univ.biUnion (fun i => endpoints c (u.2 i).1.path)

theorem sites_eq :
    (sites u c).image (fun t : ℚ => (t:ℝ)) = u.sites c.real := by
  rw [sites,biUnion_image]
  simp only [endpoints_eq]
  rfl

abbrev Lists := Guess (perfect a).size (sites u c)

def gate (v : Lists u c) : ℚ :=
  if ∀ i, check v a D (2^f) c i.val (u.2 i).1 then 1 else 0

def factor (v : Lists u c) (j : ℕ) (w : ℚ) : ℚ :=
  if consistent v j w ∧ ∀ i : u.1.val, (perfect a).orderAt 0 i.val = j →
    let e := (u.2 i).1
    (u.2 i).2 = raw (follow c e.path) (e.bits d) d w then 1 else 0

theorem gate_eq (v : Lists u c) (w : u.Lists c.real) (hv : HEq v w) :
    gate u c v = u.gate c.real (2^f) w := by
  unfold gate Marking.gate Marking.supports
  classical
  congr 1
  apply propext
  simp only [check_eq (sites_eq u c) hv,Rat.cast_pow,Rat.cast_ofNat]

theorem factor_eq (v : Lists u c) (w : u.Lists c.real) (hv : HEq v w) (j : ℕ) (y : ℚ) :
    factor u c v j y = u.factor c.real w j y := by
  unfold factor Marking.factor Marking.replies
  classical
  congr 1
  apply propext
  simp only [consistent_eq (sites_eq u c) hv,raw_eq,follow_eq]

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℚ) (r : Fin (n+1)) (h l o : ℕ)

def reader : Test (Decor P X δ H E (TurnRead.rules k)) :=
  batch a r h l o (sites u c).card (gate u c) (fun v j i => factor u c v j (T i))

theorem reader_eq :
    reader (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) u c T r h l o =
    test (u.readerBelow c.real (fun i => (T i:ℝ)) r h l o) := by
  exact batch_eq a r h l o (gate' := u.gate c.real (2^f))
    (factor' := fun w j i => u.factor c.real w j (T i)) (card_eq (sites_eq u c))
    (gate_eq u c) (fun v w hv j i => factor_eq u c v w hv j (T i))

end IntervalSums.Anchor.Subdivision.Slice.Rational.Panel
