/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketBoth
public import IntervalSums.PacketEstimateSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One common formulation for all objectives

The address and site columns handle raw comparisons. The original
layout can therefore use a blank panel. It is fixed at zero query
weights, then identified with each objective's layout by equality.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)


variable [Fintype A] [Fintype S] [Fintype Z] [Nonempty I] {ν : I → ℝ} {p : Exponent}
    (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)

local notation "layoutAt" => packetLayout P V hε hε' μ hμ weighted hn m M
local notation "Y₀" => Direct.projection m M P V μ hμ weighted
local notation "dataAt" => Direct.supplement m M P V μ hμ weighted
local notation "emptyAt" => blankRaw P V m M

omit [Fintype A] [Fintype S] [Fintype Z] [Nonempty I] in
def noProbe (α : I → ℝ) :
    ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w (emptyAt) z Unit :=
  fun _ _ _ => PatternRoles.Parallel.Probe.empty _ (fun _ _ => ())

theorem common_approx
    (hμ' : ∀ i, 0 < ν i) (hs : ∑ i, ν i = 1) (hM : 0 < M)
    (hcase : AnchorCase (heights P V μ hμ weighted) ν p m M)
    (hm : 96192 ≤ (2:ℝ)^m * ε) :
    Approx (fun z => (P.addr z).index) ν p ε (jointHull P)
      (Signed.region P (Program.augmentedRecords P layoutAt a g dataAt) Y₀) := by
  cases isEmpty_or_nonempty (AcceptedWord P) with
  | inl he =>
    refine Program.of_rounds P _ Y₀ p hμ' hs hε.le (fun ω => isEmptyElim ω) ?_
    intro s ht
    simp at ht
  | inr h =>
    let x₀ := h.some.val
    refine Program.augmented_approximation P layoutAt a g Y₀ dataAt p hμ' hs hε.le
      (Direct.supplement_nonneg m M P V μ hμ weighted) ?_
    intro w
    let α := Mixed.alpha (fun z => (P.addr z).index) w
    have ha (i : I) : α i = ∑ z with (P.addr z).index = i, |w z| := by
      simp [α,Mixed.alpha,Finset.sum_filter]
    rw [← packetLayout_fixed P V hε hε' μ hμ weighted hn m M α]
    let q := noProbe P V hε hε' μ hμ weighted hn m M α
    have he := packet_both P V hε hε' μ hμ weighted hn w α (le_refl _) emptyAt q x₀ a g ha
      hμ' hs hM hcase hm
    exact ⟨_,_,_,he,by apply le_of_eq; ring⟩

end
end IntervalSums.TurnRead.Physical
