/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSparseLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The printed matrix when the norm uses a different set of weights -/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Lower

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {N L b c n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (s : Enumerate.Input S) (a : Enumerate.Input A)
    [Fintype A] [Fintype Z] [DecidableEq I] [DecidableEq S] [DecidableEq Z] [DecidableEq A]
    [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

local notation "V₀" => d.model ε q hn he he'
local notation "F₀" => d.modelPrices ε q hn he he'
local notation "t₀" => d.coords_eq ε q (d.matches ε q hn he he') hμ
local notation "m₀" => Upper.height 17 (1/(ε:ℝ))
local notation "k₀" => Grammar.memoryAt (ε:ℝ)
local notation "Tuple" => TurnRead.Choice P V₀ k₀
local notation "Nodes" => Grammar.Nodes n (V₀).H (Scale.digits ε) k₀ S
local notation "C₀" => Candidates.degree


variable (p : Parameters.Power)


variable [Fintype S]

theorem anchor_print (ν : I → ℝ) (u : Exponent) (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hν : ∀ i, 0 < ν i) (ht : ∑ i, ν i = 1)
    (hd : Parameters.useLocal p n (1/ε) = true) (hw : Parameters.useMass p n (1/ε) = true)
    (hcase : AnchorCase (heights P V₀ μ hμ true) ν u
      (Parameters.depth 17 (1/ε)) (Parameters.order p n (1/ε))) :
    let B := printLP d ε q hn he he' hμ s a p
    Approx (fun z => (P.addr z).index) ν u ε (jointHull P) B.region ∧
      (B.size:ℝ) ≤ Candidates.bound p.real n N (1/(ε:ℝ)) (Time.D' C₀ 56) := by
  obtain ⟨b,hb⟩ := d.toData.size_exists ε
  obtain ⟨c,ho⟩ := d.toData.oracle_exists b (Fintype.card I)
  have hc : c ≤ (N+c)^1 := by rw [pow_one]; exact Nat.le_add_left _ _
  have hQ : 1 ≤ (1/ε:ℚ) := (one_le_div he).mpr he'
  have hpos := zero_lt_one.trans_le hQ
  have hm : Parameters.depth 17 (1/ε) = m₀ := by
    rw [Parameters.depth_eq 17 hpos,Rat.cast_div,Rat.cast_one]
  have hM (u : Parameters.Power) :
      Parameters.order u n (1/ε) = moment u.real n (1/(ε:ℝ)) := by
    rw [Parameters.order_eq u n hpos,Rat.cast_div,Rat.cast_one]
  have hh := Parameters.local_case p n hQ hd
  rw [Rat.cast_div,Rat.cast_one] at hh
  rw [hm,hM p] at hcase
  unfold printLP
  dsimp only
  rw [hm,hM p,if_pos hd,hw]
  simp only [inputFullPlan,inputFullGate,Position.ordinaryInput_eq]
  refine anchor_local_result d ε q hn he he' hμ true s a 1 p.real
    (FramePlan.direct (d.coords ε q true))
    (Position.localGate (Position.ordinary (d.coords ε q true)))
    ν u hn' hN hi hs ha hz (Nat.le_add_right N c) hh hb ho hc (Position.localGate_fit _)
    hν ht ?_
  letI : DecidableEq Tuple := tupleEquality
  letI : Fintype Tuple := d.modelTuples ε q hn he he' k₀ s a
  intro inst
  have he₀ : 0 < (ε:ℝ) := by exact_mod_cast he
  have he₁ : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hk : Full.cap m₀ ≤ k₀ := Nat.le_add_left _ _
  exact anchor_second P V₀ μ hμ true hn m₀ (moment p.real n (1/(ε:ℝ))) (d.coords ε q true) hk u ν
    he₀ he₁ hν ht (precision_at he₀ le_rfl ((one_le_div he₀).mpr he₁))
    (t₀ true) (by unfold Upper.moment; omega) hcase le_rfl (Scale.digits_pos he₀ he₁)

end IntervalSums.TurnRead.Physical.Build.Closed
