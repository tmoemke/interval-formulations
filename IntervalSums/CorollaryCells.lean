/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryAnchors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact cell tests with a bounded number of distinct anchors

Although the word may be much longer than the anchor set, the ratio
of any two-block coordinate span to a tested increment is O(A).
This rules out ambiguity in both endpoint and interior cells.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace HeightCap

variable {n H A m M : ℕ} {I : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (h i j : ℕ) (l : Fin (Full.cap m))

theorem width (hn : 0 < n) :
    widthAt R d h i j ≤ 8 * n := by
  have hs : d.T h (n+1) ≤ 4 * (n:ℝ) := by
    unfold Heights.T
    split
    · rename_i he
      exact Anchor.coord_end _ _ _ _ hn he.2 (d.total h).le
    rw [Nat.cast_add,Nat.cast_one]
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hb (k : ℕ) : lengthAt R d h k ≤ 4 * n := by
    have hl := (d.separated h).strict.monotone (Nat.zero_le (R.block h k).lo)
    have hu := (d.separated h).strict.monotone (Nat.succ_le_succ (R.block_hi h k))
    unfold lengthAt
    linarith [d.start h]
  exact (widthAt_le R d h i j).trans (by linarith [max_le (hb i) (hb j)])

theorem narrow {c : Anchor.Cell} (hn : 0 < n) (hu : (A:ℝ)/(2:ℝ)^m ≤ 2^M)
    (hc : (n:ℝ) < 2 * A * c.width) :
    widthAt R d h i j <
      c.width * (Full.resolution m l.val : ℝ) * (2:ℝ)^(D M l.val - 2) := by
  have hb := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^m)).mp hu
  have he : 4 + M + l.val/2 ≤ D M l.val - 2 := by unfold D; omega
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
    (mul_nonneg c.nonneg (Nat.cast_nonneg _)))
  rw [resolution_eq l.isLt,pow_add,pow_add]
  have hx : (2:ℝ)^m / 2^(l.val/2) * 2^(l.val/2) = 2^m :=
    div_mul_cancel₀ _ (by positivity)
  have hg := congrArg (fun x => c.width * (2:ℝ)^4 * 2^M * x) hx
  linarith [width R d h i j hn,mul_le_mul_of_nonneg_right hb c.nonneg]

private theorem final_le_one {c : Anchor.Cell} {D k : ℕ} {g q : ℝ} (hf : Anchor.Final D g q k c)
    (hD : 2 ≤ D) (hq : 0 < q) (hg : g < c.width * q * (2:ℝ)^(D-2)) :
    c.width ≤ 1 := by
  have h2 : (2:ℝ) ≤ (D:ℝ)^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ D by exact_mod_cast hD) 4
    linarith
  by_contra! hw
  rcases hf hw with ⟨hm,hx⟩|⟨_,hx⟩
  · have hb : (2:ℝ) ≤ k := h2.trans (by exact_mod_cast hm.le)
    exact hg.not_ge ((mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show D-2 ≤ D-1 by omega)).trans
        (pow_le_pow_left₀ (by norm_num) hb _)) (mul_nonneg c.nonneg hq.le)).trans hx)
  exact hg.not_ge ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show D-2 ≤ D by omega)).trans
      (pow_le_pow_left₀ (by norm_num) h2 _)) (mul_nonneg c.nonneg hq.le)).trans hx)

theorem boundary_le_one {c : Anchor.Cell} (hn : 0 < n) (hu : (A:ℝ)/(2:ℝ)^m ≤ 2^M)
    (hc : (n:ℝ) < 2 * A * c.width) (hl : l.val / 2 < m)
    (hs : c.width ≤ ShortHeader.mesh M (l,0,0) (widthAt R d h i j)) :
    c.width ≤ 1 := by
  by_contra! hbig
  have hq : (2:ℝ) ≤ Full.resolution m l.val := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - l.val/2)
  have he := narrow R d h i j l hn hu hc
  change c.width ≤ max 1 (widthAt R d h i j / (Full.resolution m l.val : ℝ)^D M l.val) at hs
  have hs' := (le_max_iff.mp hs).resolve_left hbig.not_ge
  have hp : (0:ℝ) < Full.resolution m l.val := by linarith
  rw [le_div_iff₀ (by positivity)] at hs'
  apply he.not_ge
  refine le_trans ?_ hs'
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c.nonneg
  have hD : 1+(D M l.val-2) ≤ D M l.val := by unfold D; omega
  refine le_trans ?_ (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Full.resolution m l.val) hD)
  rw [pow_add,pow_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hq _) hp.le

variable (q : I → Query n) (L : Levels I H) (ha : HeightCap q L A) (hn : 0 < n)
    (hu : (A:ℝ)/(2:ℝ)^m ≤ 2^M)
local notation "d₀" => coords q L

include ha hn hu

theorem certifies (v : I) (b : Bool) (hl : l.val / 2 < m) :
    certAt R d₀ (L.height v) j (Certification.endpoint d₀ v b) l M := by
  let t := Certification.endpoint d₀ v b
  let k := R.index (L.height v) t
  let u : anchorSet q L (L.height v) := ⟨endpointPos q (v,b),anchorSet_mem q L (v,b) rfl⟩
  have he {c : Anchor.Cell} (hs : c.width ≤
      ShortHeader.mesh M (l,0,0) (widthAt R d₀ (L.height v) k j)) :
      ¬c.Entire ((d₀).T (L.height v)) t.val := by
    intro ht
    have hg : t.val = u.val := Certification.endpoint_val d₀ v b
    rw [hg] at ht
    obtain ⟨hw,hc⟩ := entire_wide q L _ ha hn u ht
    exact hw.not_ge (boundary_le_one R d₀ _ _ _ l hn hu hc hl hs)
  by_contra hf
  rcases cert_failure R d₀ _ j l _ hf with hb|hb <;> exact he le_rfl hb

theorem size_zero (v : I) (b : Bool) :
    Ambiguity.size R d₀ (L.height v) M l i j (v,b) = 0 := by
  let h := L.height v
  let u : anchorSet q L h := ⟨endpointPos q (v,b),anchorSet_mem q L (v,b) rfl⟩
  let c := ((d₀).rawWitness h (R.block h i) (R.block h j) l M).toBlockDescription
  have he : c.ambiguous u.val = 0 := by
    unfold Anchor.BlockDescription.ambiguous Anchor.ambiguity
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro k hk ht
    obtain ⟨hw,hc⟩ := entire_wide q L _ ha hn u ht
    exact hw.not_ge (final_le_one (c.final k hk)
      (show 2 ≤ D M l.val by unfold D; omega) (by positivity)
      (narrow R d₀ h i j l hn hu hc))
  exact div_eq_zero_iff.mpr (Or.inl (Nat.cast_eq_zero.mpr he))

theorem exact : ExactAnchors d₀ m M := by
  refine ⟨fun R v b j l hl => certifies R j l q L ha hn hu v b hl,?_⟩
  intro X k v
  by_cases hk : k < Full.cap m
  · rcases (Ambiguity.error_nonneg X d₀ m M k v).eq_or_lt with h|h
    · exact h.symm
    obtain ⟨b,j,_,_,he⟩ := Ambiguity.attains X d₀ M ⟨k,hk⟩ v h
    exact he.trans (size_zero X _ j _ q L ha hn hu _ _)
  exact dif_neg hk

end HeightCap
end
end IntervalSums.TurnRead.Physical
