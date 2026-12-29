/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyHeader
public import IntervalSums.RationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering an individual position by rational arithmetic

After fixing the common exponent, the code depends on the source
and reference alone. The target only certifies the exponent.
-/
namespace IntervalSums.Upper.ShortHeader
open Scale.Rational

variable {m : ℕ}

def cellMesh (M : ℕ) (tag : Tag m) (f : ℕ) : ℚ :=
  max 1 (2^f / (Full.resolution m tag.1 : ℚ)^D M tag.1)

theorem cellMesh_eq (M : ℕ) (tag : Tag m) (f : ℕ) :
    (cellMesh M tag f : ℝ) = mesh M tag (2^f) := by
  simp [cellMesh,mesh]

def sourceCode (n M : ℕ) (tag : Tag m) (v l r : ℚ) (f : ℕ) : Code n m M :=
  let j := ⌊l / 2^f⌋₊
  let o := (j:ℚ) * 2^f
  let h := cellMesh M tag f
  makeCode n M tag (Enumerate.dyadic (r-l)) f (j+2-⌊v / 2^f⌋₊)
    ⌊(l-o)/h⌋₊ ⌊(r-o)/h⌋₊

theorem sourceCode_eq (n M : ℕ) (tag : Tag m) (v l r s : ℚ) :
    sourceCode n M tag v l r (Enumerate.dyadic s) = recover n M v (absolute M tag l r s) := by
  simp only [sourceCode,recover_absolute,← floor_cast,Enumerate.dyadic_eq,Grid.cell,
    Grid.origin,Grid.width,shiftAt,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_natCast,cellMesh_eq]

theorem dyadic_max (x y : ℚ) :
    Enumerate.dyadic (max x y) = max (Enumerate.dyadic x) (Enumerate.dyadic y) := by
  have hm : Monotone Enumerate.dyadic :=
    fun _ _ h => Nat.clog_mono_right _ (Nat.ceil_mono h)
  exact hm.map_max

theorem common_eq (n M : ℕ) (tag : Tag m) (v l r : ℚ) {f : ℕ}
    (hf : f < Packets.digits n) :
    (sourceCode n M tag v l r f).2.1.2.val = f := Nat.mod_eq_of_lt hf

theorem sourceCode_iff {n M : ℕ} (w : Code n m M) (tag : Tag m) (v l r a b : ℚ)
    (hs : ((max (r-l) (b-a):ℚ):ℝ) ≤ 5*n) :
    (w = recover n M v (absolute M tag l r (max (r-l) (b-a) : ℚ))) ↔
      w = sourceCode n M tag v l r w.2.1.2.val ∧
        max (Enumerate.dyadic (r-l)) (Enumerate.dyadic (b-a)) = w.2.1.2.val := by
  have hf : Enumerate.dyadic (max (r-l) (b-a)) < Packets.digits n := by
    rw [Enumerate.dyadic_eq]
    exact exponent_bound hs
  rw [← sourceCode_eq,← dyadic_max]
  constructor
  · intro h
    rw [h,common_eq n M tag v l r hf]
    exact ⟨rfl,rfl⟩
  rintro ⟨h,hf'⟩
  rw [hf']
  exact h


theorem own_eq (n M : ℕ) (tag : Tag m) (v l r : ℚ) (f : ℕ)
    (hs : ((r-l:ℚ):ℝ) ≤ 5*n) :
    (sourceCode n M tag v l r f).2.1.1.val = Enumerate.dyadic (r-l) := by
  apply Nat.mod_eq_of_lt
  rw [Enumerate.dyadic_eq]
  exact exponent_bound hs

/-- Two separate predicates on the source and target. -/
theorem separated_iff {n M : ℕ} (w : Code n m M) (tag : Tag m) (v l r a b : ℚ)
    (hs : ((max (r-l) (b-a):ℚ):ℝ) ≤ 5*n) :
    (w = recover n M v (absolute M tag l r (max (r-l) (b-a) : ℚ))) ↔
      w = sourceCode n M tag v l r w.2.1.2.val ∧
        max w.2.1.1.val (Enumerate.dyadic (b-a)) = w.2.1.2.val := by
  rw [sourceCode_iff _ _ _ _ _ _ _ hs]
  apply and_congr_right
  intro h
  have he := (congrArg (fun y : Code n m M => y.2.1.1.val) h).trans
    (own_eq n M tag v l r _ ((Rat.cast_le.mpr (le_max_left ..)).trans hs))
  rw [show w.2.1.1.val = _ from he]

end IntervalSums.Upper.ShortHeader
