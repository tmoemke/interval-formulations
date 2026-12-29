/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAnchorRows
public import IntervalSums.MachineAnchorWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact anchor tests for the mass table actually printed by the machine

The same bound on the layer mass rules out an entire endpoint
increment inside either a boundary cell or a final subdivision cell.
-/
namespace IntervalSums.Machine.GramLP.Request
open TurnRead.Physical Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions
open scoped Classical
noncomputable section

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
open Finset
local notation "L" => Scale.levels p.P p.model
local notation "d₀" => p.representativeHeight
variable {K m M : ℕ}
open Decorated Flow Flow.System Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem finalCell {c : Anchor.Cell} {D k : ℕ} {g q : ℝ} (hf : Anchor.Final D g q k c)
    (hD : 2 ≤ D) (hq : 0 < q) (hg : g < c.width * q * (2:ℝ)^(D-2)) :
    c.width ≤ 1 := by
  have large {t : ℝ} {a : ℕ} (ht : 2 ≤ t) (ha : D - 2 ≤ a) : g < c.width * q * t^a :=
    hg.trans_le (mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha).trans
        (pow_le_pow_left₀ (by norm_num) ht _)) (mul_nonneg c.nonneg hq.le))
  have hs : (2:ℝ) ≤ (D:ℝ)^4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show (2:ℝ) ≤ D by exact_mod_cast hD) 4
    linarith
  by_contra! hw
  rcases hf hw with ⟨hl,hu⟩|⟨_,hu⟩
  · exact (large (hs.trans (by exact_mod_cast hl.le)) (by omega)).not_ge hu
  exact (large hs (by omega)).not_ge hu

private theorem representative_zero (ha : HeightCap p.P.query L K)
    (hu : (K:ℝ)/(2:ℝ)^m ≤ 2^M) (R : RankData n p.model.H) (i j : ℕ)
    (l : Fin (Full.cap m)) (v : I) (b : Bool) :
    Ambiguity.size R d₀ ((L).height v) M l i j (v,b) = 0 := by
  let h := (L).height v
  let u : anchorSet p.P.query L h := ⟨endpointPos p.P.query (v,b),anchorSet_mem _ _ _ rfl⟩
  let c := ((d₀).rawWitness h (R.block h i) (R.block h j) l M).toBlockDescription
  have he : c.ambiguous u.val = 0 := by
    unfold Anchor.BlockDescription.ambiguous Anchor.ambiguity
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro k hk ht
    obtain ⟨hw,hc⟩ := p.representative_width h ha u ht
    exact hw.not_ge (finalCell (c.final k hk)
      (show 2 ≤ D M l.val by unfold D; omega) (by positivity)
      (HeightCap.narrow R d₀ h i j l p.hn hu hc))
  exact div_eq_zero_iff.mpr (Or.inl (Nat.cast_eq_zero.mpr he))

theorem representative_exact (ha : HeightCap p.P.query L K)
    (hu : (K:ℝ)/(2:ℝ)^m ≤ 2^M) :
    ExactAnchors (heights p.P p.model (fun i => (p.representative i : ℝ))
      p.representative_nonneg true) m M := by
  constructor
  · intro R v b j l hl
    let h := (L).height v
    let t := Certification.endpoint d₀ v b
    let k := R.index h t
    let u : anchorSet p.P.query L h := ⟨endpointPos p.P.query (v,b),anchorSet_mem _ _ _ rfl⟩
    have he {c : Anchor.Cell} (hs : c.width ≤ ShortHeader.mesh M (l,0,0) (widthAt R d₀ h k j)) :
        ¬c.Entire ((d₀).T h) t.val := by
      intro ht
      have hg : t.val = u.val := Certification.endpoint_val d₀ v b
      rw [hg] at ht
      obtain ⟨hw,hc⟩ := p.representative_width h ha u ht
      exact hw.not_ge (HeightCap.boundary_le_one R d₀ h k j l p.hn hu hc hl hs)
    by_contra hf
    rcases cert_failure R d₀ h j l _ hf with hb|hb <;> exact he le_rfl hb
  intro X k v
  by_cases hk : k < Full.cap m
  · rcases (Ambiguity.error_nonneg X d₀ m M k v).eq_or_lt with h|h
    · exact h.symm
    obtain ⟨b,j,_,_,he⟩ := Ambiguity.attains X d₀ M ⟨k,hk⟩ v h
    exact he.trans (p.representative_zero ha hu X _ j _ _ _)
  exact dif_neg hk

end
end IntervalSums.Machine.GramLP.Request
