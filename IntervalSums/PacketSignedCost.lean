/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedGrant

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing the physical sites charged to one anchor
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]



variable (R : RankData n H) (D : Heights n I H) (M : ℕ) (j : I × Bool)

def anchorCost (m : ℕ) :=
  Shift.penalty H (D.levels.height j.1) (Full.cap m) (R.r (anchorPos D j)) (2^m)

namespace Site
variable (G : Site n H m)

def unitCost :=
  if G.grant R D M j then 1 / (2:ℝ)^(m-G.d.val/2) else 0

theorem grant_cost (hg : G.grant R D M j) :
    36 / (2:ℝ)^(m-G.d.val/2) ≤ anchorCost R D j m := by
  obtain ⟨hl,_,hs⟩ := G.grant_source R D M j hg
  unfold anchorCost
  rw [hl,← Turns.fee_eq]
  change _ ≤ Turns.fee H G.h.val (Full.cap m)
    (Turns.memory _ (R.index G.h.val (anchorPos D j))) _
  rw [hs]
  refine le_trans (b := 36 * (2:ℝ)^(G.d.val/2) / 2^m) ?_ (Shift.le_penalty (by positivity) ?_)
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  have he := hg.1.2.2.2.2
  cases hd : G.dir with
  | none =>
    rw [hd] at he
    rw [he.1]
    exact Or.inl rfl
  | some b =>
    rw [hd] at he
    rw [he.2.2.2,lookup_opposite H m G.h.val he.2.2.1]
    exact (lookup_sound ..).imp_right fun h => ⟨!b,h⟩

end Site

def granted (m : ℕ) := ∑ G : Site n H m, G.unitCost R D M j

theorem granted_le (m : ℕ) : granted R D M j m ≤ anchorCost R D j m / 18 := by
  let f (d : Option Bool) (G : Site n H m) :=
    if G.dir = d then G.unitCost R D M j else 0
  have one (d : Option Bool) : ∑ G, f d G ≤ anchorCost R D j m / 36 := by
    by_cases h : ∃ G : Site n H m, G.grant R D M j ∧ G.dir = d
    · obtain ⟨G,hg,hd⟩ := h
      rw [sum_eq_single G]
      · simp only [f,Site.unitCost,if_pos hg,if_pos hd]
        have he := G.grant_cost R D M j hg
        rw [div_eq_mul_inv] at he ⊢
        linarith
      · intro F _ hn
        unfold f Site.unitCost
        split
        · rename_i hf
          exact if_neg fun hf' => hn (F.grant_unique R D M j hf' hg (hf.trans hd.symm))
        rfl
      · simp
    · have he : ∀ G, f d G = 0 := by
        intro G
        unfold f Site.unitCost
        split
        · rename_i hd
          exact if_neg fun hg => h ⟨G,hg,hd⟩
        rfl
      simp only [he,sum_const_zero]
      exact div_nonneg (Shift.penalty_nonneg _ _ _ _ (by positivity)) (by norm_num)
  have he : granted R D M j m = ∑ G, f none G + ∑ G, f (some j.2) G := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun G _ => ?_
    by_cases hg : G.grant R D M j
    · rcases (G.grant_source R D M j hg).2.1 with h|h <;> simp [f,h]
    · simp [f,Site.unitCost,hg]
  rw [he]
  linarith [one none,one (some j.2)]

end
end IntervalSums.TurnRead.Physical.Direct
