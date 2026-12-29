/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketAmbiguityEvent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted and physical ambiguity estimates on actual blocks

The common width used by the final mark cells is exactly the
dyadically rounded larger length of the two rank blocks.
-/
namespace IntervalSums.TurnRead.Physical.Ambiguity
open Classical Flow Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
  Finset RankData Anchor Certification
noncomputable section

variable {n H h m M k : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (L : Law (RankData n H))


theorem pair_weight (h i j : ℕ) (l : Fin (Full.cap m)) (hn : 0 < n)
    (hw : d.weighted = true) (hp : 0 < d.mass h) (hM : 0 < M) :
    (∑ x, |d.weight h x| * size R d h M l i j x ^ M) ≤
      d.mass h * widthAt R d h i j / (n * (Full.resolution m l.val : ℝ)^M) := by
  let c := d.rawWitness h (R.block h i) (R.block h j) l M
  have he : d.T h = Anchor.coord n (d.mass h) (d.weight h) d.anchor :=
    funext fun _ => if_pos ⟨hw,hp⟩
  have hh (T : ℕ → ℝ) (ht : T = Anchor.coord n (d.mass h) (d.weight h) d.anchor)
      (u : BlockDescription (R.block h i) (m-l.val/2) (D M l.val) T (widthAt R d h i j)) :
      (∑ x, |d.weight h x| * (u.ambiguous (d.anchor x) : ℝ) ^ M) ≤
        d.mass h * widthAt R d h i j / n := by
    subst T
    exact BlockDescription.weighted _ _ hn hp (IntervalSums.Grid.width_pos _).le hM
      (by unfold D; omega) u
  simp only [size,Heights.ambiguous,div_pow,← mul_div_assoc,← sum_div]
  exact (div_le_div_of_nonneg_right (hh _ he c.toBlockDescription)
    (by positivity : 0 ≤ (Full.resolution m l.val : ℝ)^M)).trans_eq (by ring)

theorem physical_width (h i j : ℕ) (l : Fin (Full.cap m))
    (hn : 0 < n) (hw : d.weighted = false) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    widthAt R d h i j / (Full.resolution m l.val : ℝ) ≤ 2^(D M l.val - 2) := by
  have hh := widthAt_physical R d h i j hn hw
  have hg := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hp
  rw [resolution_eq l.isLt,div_le_iff₀ (by positivity)]
  have he : 3 + M + l.val/2 ≤ D M l.val - 2 := by unfold D; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he) (by positivity))
  rw [pow_add,pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  linarith

theorem size_physical (h i j : ℕ) (l : Fin (Full.cap m)) (x : I × Bool)
    (hn : 0 < n) (hw : d.weighted = false) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M) :
    size R d h M l i j x = 0 := by
  let c := d.rawWitness h (R.block h i) (R.block h j) l M
  have he := c.toBlockDescription.physical_exact (d.separated h)
    (show 2 ≤ D M l.val by unfold D; omega) (physical_width R d h i j l hn hw hp) (d.anchor x)
  exact (div_eq_zero_iff.mpr (Or.inl (Nat.cast_eq_zero.mpr he)))

theorem error_physical (hn : 0 < n) (hw : d.weighted = false) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (k : ℕ) (v : I) : error R d m M k v = 0 := by
  by_cases hk : k < Full.cap m
  · rcases (error_nonneg R d m M k v).eq_or_lt with h|h
    · exact h.symm
    obtain ⟨b,j,_,_,he⟩ := attains R d M ⟨k,hk⟩ v h
    exact he.trans (size_physical R d _ _ _ _ _ hn hw hp)
  exact dif_neg hk

end
end IntervalSums.TurnRead.Physical.Ambiguity
