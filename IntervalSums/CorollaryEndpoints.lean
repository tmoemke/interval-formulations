/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CorollaryParameters
public import IntervalSums.PacketFormSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Upper endpoint corollary for the small-parameter regime

The physical number of cuts enters the polynomial factor only.
The exponent uses the maximum number of distinct tested anchors
at a single query height, with no bound on interior score cuts.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Lower Mixed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

set_option maxHeartbeats 600000 in
theorem endpoint_small :
    ∃ C : ℕ, ∀ (p : Exponent) (n k N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (hε : 0 < ε) (hε' : ε ≤ 1) (ν : I → ℝ) (hn : 0 < n),
      (∀ i, 0 < ν i) → (∑ i, ν i) = 1 →
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      HeightCap P.query (Scale.levels P V) k → beta p k Q ≤ Real.sqrt Q →
      ∃ (M : ℕ) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool),
        Approx (fun z => (P.addr z).index) ν p ε (jointHull P)
          (jointRegion P V hε hε' μ hμ weighted hn (height 17 Q) M) ∧
        (Nat.card (Signed.Fields
            (JointColumns P V hε hε' μ hμ weighted hn (height 17 Q) M)
            (Signed.axes n A Z)) : ℝ) ≤
          (2:ℝ)^(C * (Q * rate p k Q)) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := joint_equations_bound 17
  refine ⟨C+C,?_⟩
  intro p n k N Q ε S A I Z _ _ _ _ _ P V he he' ν hn hν ht hn₂ hN hi hs ha hz hq hQ hk hb
  obtain ⟨r,μ,hμ,weighted,hb',hr,hc⟩ := anchorParameters P V ν p hn hν hk hQ hb
  have hm := moment_bounds r n (zero_lt_one.trans_le hQ)
  refine ⟨moment r n Q,μ,hμ,weighted,?_,?_⟩
  · exact joint_approx P V he he' μ hμ weighted hn _ _ hν ht
      ((by decide : 0 < 2).trans_le hm.1) hc (precision_at he hq hQ)
  exact (hC r n N Q ε S A I Z P V he he' μ hμ weighted hn hn₂ hN hi hs ha hz hq hQ hb').trans
    (anchor_size p C (by omega) hQ hr)

end
end IntervalSums.TurnRead.Physical
