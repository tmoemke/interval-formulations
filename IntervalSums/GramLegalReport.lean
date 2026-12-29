/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalDownEdge
public import IntervalSums.GramLegalVerifierPath
public import IntervalSums.GramLegalSiteName

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verifier's local observation

Record the endpoint cells, the absolute leaf name and the seed. An
inactive descent gives no observation. For a pivot still pending at a
child, the two reports agree across the edge, including absence.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData Direct
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace PacketExperiment

variable (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

local notation "book" => (legalInstall P V μ hμ mode hn m M e.verify e.search).catalogue
local notation "site" => legalPlacement P V μ hμ mode hn m
local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (TurnRead.base P V k)
local notation "D₀" => heights P V μ hμ mode

def report (v : Tuple) (b : PhysicalSeeds m M) (j : (book).Key v b)
    (r : Fin (m+1)) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size) : Option (PacketPlan.VerifierName M d) :=
  let s : Fin 16 × PatternRoles.Route m := (c,⟨d,.inr r⟩)
  if he : Placement.enabled j.1 s then
    some (Cuts.pathCells (site v) (j.1,b) s,e.downName v b j s he i,b)
  else none

def reportAt (v : Tuple) (b : PhysicalSeeds m M) (j : (book).Key v b)
    (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size) :=
  e.report v b j ⟨min (h-level P V v) m, by omega⟩ c d i

theorem report_step {v p : Tuple} {b : PhysicalSeeds m M} {j : (book).Key v b}
    {l : (book).Key p b} (edge : e.DownEdge v p b j l)
    (lev : level P V p = level P V v + 1) (h : ℕ) (c : Fin 16) (d : Fin (Full.cap m))
    (i : Fin (perfect (m-d.val/2)).size)
    (ha : active id h (rankTest (m-d.val/2) h i) (src v)) :
    e.reportAt v b j h c d i = e.reportAt p b l h c d i := by
  obtain ⟨_,_,hd⟩ := Tally.carry_geometry (Or.inr ha)
  have hl : level P V v < h := ha.choose_spec.2.1
  let s := markSlot h c d v
  have hs : Cuts.inherited s := by
    change 0 < min (h-level P V v) m
    omega
  have hf : Placement.fits s.2.1 (PatternRoles.Route.level s.2) := by
    change min (h-level P V v) m ≤ m-d.val/2
    omega
  have he := edge.1.parent s hs
  rw [and_iff_right hf] at he
  let r : Fin (m+1) := ⟨min (h-level P V v) m - 1,by omega⟩
  have eq : (⟨min (h-level P V p) m,by omega⟩ : Fin (m+1)) = r := by
    apply Fin.ext
    dsimp only [r]
    omega
  unfold reportAt
  rw [eq]
  unfold report
  dsimp only
  by_cases en : Placement.enabled j.1 s
  · have ep := he.mp en
    erw [dif_pos en,dif_pos ep]
    have hc := edge.1.cells s hs
    rw [if_pos hf] at hc
    exact congrArg some (Prod.ext hc (Prod.ext (edge.2.2 s hs en ep i
      (Tally.carry_mem (.inr ha) c (j.1,b) en)) rfl))
  erw [dif_neg en,dif_neg (mt he.mpr en)]

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
