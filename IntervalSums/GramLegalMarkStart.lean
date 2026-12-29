/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalWidths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification source on an arbitrary legal tree

The saved key may come from a different legal derivation. Its tuple
fixes the two cuts of the source. These cuts and the observed common
exponent determine the physical header and both endpoint cells even
when the target in that local derivation differs from the actual one.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Tally
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode}
    {hn : 0 < n} {v : Choice P V k} {w : Key n m M}
    (hw : LocalKey μ hμ mode hn v w)
    (R : RankData n V.H) {ω : Legal (base P V k)} (hv : labelled P V v ω)
    (hr : ∀ t, R.r t = TurnRead.rank ω.val t)
    (dir : Option Bool) (d : Fin (Full.cap m))

local notation "D₀" => heights P V μ hμ mode
local notation "source" => legalNode P V m v
local notation "site" => legalPlacement P V μ hμ mode hn m v
local notation "u" => level P V v
local notation "x₀" => R.index u (src v).1.lo
local notation "B" => R.block u x₀
local notation "C" => R.block u (Cuts.dest x₀ dir)
local notation "slot" => Cuts.sourceSlot d dir

variable (heq : ∀ a, dir = some a → width (skeleton w.1) d a = observed (heights P V μ hμ mode) R v a)

include hw hv hr heq

private theorem LocalKey.source_pair :
    (Placement.enabled w.1 slot ↔ Cuts.present R u x₀ dir) ∧
    (Placement.enabled w.1 slot →
      Cuts.pathHeader site w slot = ((D₀).pairOrigin u B C d w.2).H ∧
      Cuts.pathCells site w slot = some (Cuts.blockCells mode u B C ((D₀).T u) d M)) := by
  obtain ⟨hl,hu⟩ := block_bounds R v hv hr
  obtain ⟨ξ,hξ,hw⟩ := hw
  obtain ⟨r,hf,_⟩ := legal_selected P V m v ξ hξ
  cases dir with
  | none =>
    have h := Cuts.pair_at source D₀ hn r hf w hw (fun _ => 0) d r.x r.occ (Or.inl rfl)
      B B hl hu (hl.trans r.cuts.left) (Nat.succ.inj (hu.trans r.cuts.right))
    have hc := Cuts.pair_cells source D₀ hn r hf w hw d r.x r.occ (Or.inl rfl)
      B B hl hu (hl.trans r.cuts.left) (Nat.succ.inj (hu.trans r.cuts.right))
    rw [Cuts.direction,if_pos rfl] at h hc
    exact ⟨iff_of_true h.1 trivial,fun _ => ⟨h.2.1,hc⟩⟩
  | some a =>
    have he := heq a rfl
    have hp : Placement.enabled w.1 (Cuts.switchDownSlot d a) ↔
        Cuts.present R u x₀ (some a) := by
      rw [← width_enabled,he,observed]
      split
      · next h => exact iff_of_true rfl h
      · next h => exact iff_of_false (by simp) h
    refine ⟨by rw [← Cuts.switch_source]; exact hp,?_⟩
    intro hen
    rw [← Cuts.switch_source] at hen
    obtain ⟨y,hy,hne,hd,hsc⟩ := Cuts.source_scales source D₀ hn r hf w hw d a hen B hl hu
    let E := r.X.block u y
    have h := Cuts.pair_at source D₀ hn r hf w hw (fun _ => 0) d y hy hne B E hl hu rfl rfl
    have hc := Cuts.pair_cells source D₀ hn r hf w hw d y hy hne B E hl hu rfl rfl
    rw [hd] at h hc
    rw [width_path (Cuts.placement source D₀ hn),hsc,observed,if_pos (hp.mp hen),Option.map_some] at he
    have hs : Cuts.blockScales B E ((D₀).T u) =
        Cuts.blockScales B (R.block u (Cuts.dest x₀ (some a))) ((D₀).T u) :=
      Prod.ext rfl (Option.some.inj he)
    refine ⟨h.2.1.trans ?_,hc.trans ?_⟩
    · exact (D₀).pairHeader_same _ _ _ hs
    exact congrArg some (Cuts.blockCells_same _ _ hs)

theorem LocalKey.down_iff : Placement.enabled w.1 slot ↔ Cuts.present R u x₀ dir :=
  (hw.source_pair R hv hr dir d heq).1

theorem LocalKey.down_site (hen : Placement.enabled w.1 slot) :
    Cuts.pathHeader site w slot = ((D₀).pairOrigin u B C d w.2).H ∧
    Cuts.pathCells site w slot = some (Cuts.blockCells mode u B C ((D₀).T u) d M) :=
  (hw.source_pair R hv hr dir d heq).2 hen

end
end IntervalSums.TurnRead.Physical.Build.Closed.Tally
