/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSiteRecords
public import IntervalSums.PacketSignedServing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Partitioning every direct charge by physical site
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]
variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (M : ℕ)
    (G : Site n V.H m) (R : RankData n V.H) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "i₀" => R.index h₀ (endpointCut P z b)
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b
local notation "dist" => distance P V z m (Turns.memory _ j₀) sel b


variable (α : I → ℝ) (s : PhysicalSeeds m M)

def chargeAt :=
  if G.Realized R ∧ delivered P V μ hμ weighted M G z b then
    2 / (2:ℝ)^(m-G.d.val/2) *
      (G.pair M (fun _ : Unit => R) () s).disagreements D₀ G.h.val G.d G.dir α (endpt).val
  else 0

theorem charges_split :
    ∑ G : Site n V.H m, chargeAt P V μ hμ weighted M G R z b α s =
      charge P V μ hμ weighted α R s z b := by
  let G := selectedSite P V μ hμ weighted M R z b (m := m)
  by_cases hn : sel b = none
  · rw [charge,hn]
    refine sum_eq_zero fun T _ => if_neg fun ht => ?_
    exact (serving_selected P V μ hμ weighted M T R z b ht.1 ht.2).1 hn
  rw [sum_eq_single_of_mem (f := fun T => chargeAt P V μ hμ weighted M T R z b α s)
      G (mem_univ _) (fun T _ ht => if_neg fun h =>
        ht (serving_selected P V μ hμ weighted M T R z b h.1 h.2).2),
    chargeAt,if_pos (selected_serving P V μ hμ weighted M R z b hn)]
  let x : PairSample m M := ⟨R.block h₀ i₀,R.block h₀ j₀,s⟩
  have he : G.pair M (fun _ : Unit => R) () s = x := by
    unfold G Site.pair selectedSite
    rw [Site.src_between,Site.dst_between]
    rfl
  rw [he]
  change 2 / (2:ℝ)^(m-(dist).val/2) *
    x.disagreements D₀ h₀ dist (route sel b) α (endpt).val = _
  unfold distance route charge
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hn
  rw [hc]
  cases c <;> rfl

end
end IntervalSums.TurnRead.Physical.Direct
