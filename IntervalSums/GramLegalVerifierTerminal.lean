/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalVerifierPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shared terminal coordinates and existence of a verifier

The same tuple in two legal trees can have different ancestor blocks.
For a threshold verified at that tuple, the two marks agree because
both are the cut determined by the tuple. Every occupied block has
such a verifier in the enlarged tree.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Decorated Flow Flow.System Finset Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions RankData Direct Enlarged
  Comparison.Pivot.Band Anchor.Subdivision.Witness Comparison.Pivot.Band.MarkRoute

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)]

theorem Tally.verifier_coords (D : Heights n I V.H) (R : RankData n V.H)
    {v : Choice P V k} {ω ξ : Legal (TurnRead.base P V k)}
    (ht : 0 < ω.val.count v) (hs : 0 < ξ.val.count v)
    (hr : ∀ c, R.r c = TurnRead.rank ω.val c)
    (hk : m+Full.cap m ≤ k) {h : ℕ} {d : Fin (Full.cap m)}
    {i : Fin (perfect (m-d.val/2)).size}
    (hv : verifies id h (rankTest (m-d.val/2) h i) v) :
    Anchor.Subdivision.coords ((legalRanks P V ξ).block h
      ((legalRanks P V ξ).index h (src v).1.lo)) (m-d.val/2) (D.T h)
      ((perfect (m-d.val/2)).orderAt 0 i) =
    Anchor.Subdivision.coords (R.block h (R.index h (src v).1.lo)) (m-d.val/2) (D.T h)
      ((perfect (m-d.val/2)).orderAt 0 i) := by
  have ha : m-d.val/2 ≤ k := by omega
  have he := site_mark (canonical_site (R := legalRanks P V ξ) ξ.property (fun _ => rfl) hs hv) ha
  have he' := site_mark (canonical_site ω.property hr ht hv) ha
  exact congrArg (D.T h) (he.symm.trans he')

namespace PacketPlan

attribute [local instance] states labels eqU eqT
variable {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)

local notation "R₀" => projectedRanks L.proj
local notation "v₀" => L.proj.tuple

theorem verifier_exists {x : Flow.Tree L.T} (hx : L.system.Accepted x)
    (h : Fin (V.H+1)) (d : Fin (Full.cap m)) (i : Fin (perfect (m-d.val/2)).size)
    {z : ℕ} (hz : z ∈ (R₀ x).occupied h.val) :
    ∃ t, 0 < x.count t ∧ verifies id h.val (rankTest (m-d.val/2) h.val i) (v₀ t) ∧
      (R₀ x).index h.val (src (v₀ t)).1.lo = z := by
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
  have ha := L.proj.accepted hx
  have hr (c) : (R₀ x).r c = TurnRead.rank (x.map L.proj.tuple) c := by
    rw [projectedRanks,dif_pos ha]
    rfl
  have he := Closed.MarkRoute.verifier_count ha hr h c (rankTest (m-d.val/2) h.val i)
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne (one_ne_zero : (1:ℝ) ≠ 0))
  refine ⟨x.tupleAt j,Flow.Tree.count_top_of_mem_subtrees (List.get_mem x.subtrees j),?_⟩
  exact of_not_not fun hno => hj (if_neg hno)

end PacketPlan

end
end IntervalSums.TurnRead.Physical.Build.Closed
