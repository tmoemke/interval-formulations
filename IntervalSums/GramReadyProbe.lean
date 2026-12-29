/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyPosition
public import IntervalSums.GramReadyScript
public import IntervalSums.UniformBinSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a proposed endpoint response using rational arithmetic

The absolute origin and both endpoint offsets are decoded from the
reference cut and the supplied short code. Both endpoint comparisons
may use the same seed.
-/
namespace IntervalSums.Upper.ShortHeader
open Uniform Comparison

variable {n m M : ℕ}

def endpoint (v : ℚ) (w : Code n m M) (b : Bool) : ℚ :=
  let f := w.2.1.2.val
  let o := ((⌊v / 2^f⌋₊ + w.2.2.1.val - 2 : ℕ) : ℚ) * 2^f
  let j := if b then w.2.2.2.2 else w.2.2.2.1
  o + j.val * cellMesh M w.1 f

theorem endpoint_eq (v : ℚ) (w : Code n m M) (b : Bool) :
    (endpoint v w b : ℝ) = if b then (decode w v).last.lo else (decode w v).first.lo := by
  cases b <;>
    simp only [endpoint,decode,← Scale.Rational.floor_cast,Rat.cast_div,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,cellMesh_eq,if_true,
      Bool.false_eq_true,if_false]

def point (n : ℕ) (y : ℚ) : Number (Uniform.digits n) :=
  ⟨⌊y⌋₊ % 2^Uniform.digits n,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

abbrev SeedAt (n m : ℕ) := Seed _ (zero_lt_one.trans (scale_gt n m))

abbrev Replies (n m : ℕ) := Bool → Script (Uniform.scale n m) (Uniform.scale n m)

def accepted (s : SeedAt n m) (e : Replies n m) (v : ℚ) (w : Option (Code n m M)) : Bool :=
  decide (∀ b, Script.check s (e b) (point n ((w.map fun z => endpoint v z b).getD 0)) = true)

theorem accepted_iff (s : SeedAt n m) (e : Replies n m) (v : ℚ) (w : Option (Code n m M)) :
    accepted s e v w = true ↔ ∀ b,
      Script.accepts s (e b) (point n ((w.map fun z => endpoint v z b).getD 0)) := by
  simp only [accepted,decide_eq_true_eq,Script.check_iff]

end IntervalSums.Upper.ShortHeader
