/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineAnchorMass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Every tested cell containing a complete anchor increment is wide -/
namespace IntervalSums.Machine.GramLP.Request
open TurnRead.Physical Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions
open scoped Classical
noncomputable section

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
open Finset
local notation "L" => Scale.levels p.P p.model
local notation "d₀" => p.representativeHeight
variable {K m M : ℕ}
open Anchor

theorem representative_width (h : ℕ) (ha : HeightCap p.P.query L K)
    (u : anchorSet p.P.query L h) {c : Anchor.Cell} (he : c.Entire ((d₀).T h) u.val) :
    1 < c.width ∧ (n:ℝ) < 2 * K * c.width := by
  let d := p.representativeHeight
  let j := p.firstAt h u
  have hw : d.weight h j = 1 := p.representative_unit h u
  have hh : c.Entire (d.T h) (d.anchor j) := by
    change c.Entire (d.T h) (endpointPos p.P.query j)
    rw [(p.firstAt_spec h u).2.2]
    exact he
  have hx : 1 ≤ Grid.total (d.weight h) := by
    refine le_trans ?_ (single_le_sum (f := fun z => |d.weight h z|)
      (fun z _ => abs_nonneg _) (mem_univ j))
    change 1 ≤ |d.weight h j|
    rw [hw,abs_one]
  rw [d.total] at hx
  have hn := p.hn
  have hs := d.tied_weight h hn rfl (by linarith) c
  have hg : (1:ℝ) ≤ d.mass h * c.width / n := by
    refine le_trans ?_ ((single_le_sum
      (f := fun z => if c.Entire (d.T h) (d.anchor z) then |d.weight h z| else 0)
      (fun z _ => ite_nonneg (abs_nonneg _) le_rfl) (mem_univ j)).trans hs)
    rw [if_pos hh,hw,abs_one]
  rw [le_div_iff₀ (by positivity),one_mul] at hg
  have ht := hg.trans (mul_le_mul_of_nonneg_right (p.representative_mass h ha) c.nonneg)
  exact ⟨he.wide (d.separated h),by linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]⟩

end
end IntervalSums.Machine.GramLP.Request
