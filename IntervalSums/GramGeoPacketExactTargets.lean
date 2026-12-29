/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactTargets
public import IntervalSums.GramPayoffZeroEntryDefs
public import IntervalSums.GramGeoPacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Each address has a unique target in the sampled tree
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}

local notation "saved" => Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
local notation "fullTuple" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W

variable {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {T : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}

namespace VerifierTree

variable (H : VerifierTree weight hk probe T)

include H

omit H [Fintype Z] in
theorem node_count (j : T.Node) : 0 < T.count (T.tupleAt j) :=
  Flow.Tree.count_top_of_mem_subtrees (List.get_mem T.subtrees j)

theorem target_count (z : Z) :
    (∑ j : T.Node, if (T.tupleAt j).2.2.2.2.targets z then (1:ℝ) else 0) = 1 := by
  let h := RankData.level P (Scale.levels P V) z
  let c := (P.addr z).cut
  let g : Fin (2^k) → ℝ := fun _ => 1
  have hh : h ≤ V.H+1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
  have he := read id c g (carries k) le_rfl hh H.projected
  rw [Flow.Tree.map_total,← Flow.Tree.sum_nodes] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨_,hw⟩ := H.witness (T.tupleAt j) (node_count (T := T) j)
  rw [hw.tuple]
  unfold Packet.targets observe localRead
  cases (src (T.tupleAt j).2.2.2.2.tuple).2 <;>
    simp [h,g,c,level,eq_comm]

theorem target_unique (z : Z) : ∃! j : T.Node, (T.tupleAt j).2.2.2.2.targets z := by
  let s := univ.filter (fun j : T.Node => (T.tupleAt j).2.2.2.2.targets z)
  have he : (s.card : ℝ) = 1 := by
    simpa only [s,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using H.target_count z
  obtain ⟨j,hj⟩ := card_eq_one.mp (show s.card = 1 by exact_mod_cast he)
  have hf (i : T.Node) : (T.tupleAt i).2.2.2.2.targets z ↔ i = j := by
    rw [← mem_singleton,← hj,mem_filter,and_iff_right (mem_univ _)]
  exact ⟨j,(hf j).mpr rfl,fun _ => (hf _).mp⟩

def targetNode (z : Z) : T.Node := (H.target_unique z).exists.choose

def targetTuple (z : Z) : fullTuple := T.tupleAt (H.targetNode z)

def targetPacket (z : Z) : saved := (H.targetTuple z).2.2.2.2

theorem target_spec (z : Z) : (H.targetPacket z).targets z :=
  (H.target_unique z).exists.choose_spec

theorem target_witness (z : Z) :
    ∃ ω, PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe ω (H.targetTuple z) :=
  H.witness _ (node_count (T := T) _)

theorem target_eq (z : Z) {j : T.Node} (hj : (T.tupleAt j).2.2.2.2.targets z) :
    j = H.targetNode z := (H.target_unique z).unique hj (H.target_spec z)

theorem sum_targetTuples (F : fullTuple → Z → ℝ) :
    T.total (fun t => ∑ z, if t.2.2.2.2.targets z then F t z else 0) =
      ∑ z, F (H.targetTuple z) z := by
  rw [← T.sum_nodes,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single_of_mem (H.targetNode z) (mem_univ _)]
  · exact if_pos (H.target_spec z)
  · exact fun _ _ hn => if_neg fun ht => hn (H.target_eq z ht)

theorem sum_targets (F : saved → Z → ℝ) :
    T.total (fun t => ∑ z, if t.2.2.2.2.targets z then F t.2.2.2.2 z else 0) =
      ∑ z, F (H.targetPacket z) z :=
  H.sum_targetTuples fun t z => F t.2.2.2.2 z

end VerifierTree

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
