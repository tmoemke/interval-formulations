/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointLP
public import IntervalSums.CorollaryEndpoints
public import IntervalSums.CorollaryRates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# LP inequalities for the endpoint and arbitrary-length corollaries

The same comparison between the small-parameter and uniform estimates
works with a length bound or a bound on the number of anchors.
-/
namespace IntervalSums.Corollary
open Classical Upper Lower Mixed TurnRead.Physical
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- A single degree, independent of all the inputs and the norm. -/
abbrev SizeBound (R : Exponent → ℕ → ℝ → ℝ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * R p n Q)) * (N:ℝ)^C)

def Uniform : Prop := SizeBound (fun _ _ Q => logTwo (2*Q))

theorem small :
    ∃ C : ℕ, ∀ (p : Exponent) (n k N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      HeightCap P.query (Scale.levels P V) k → beta p k Q ≤ Real.sqrt Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p k Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := joint_columns_bound 17
  refine ⟨C+C,?_⟩
  intro p n k N Q ε S A I Z _ _ _ _ _ P V he he' ν hν ht hn₂ hN hi hs ha hz hq hQ hk hb
  have hn : 0 < n := by omega
  obtain ⟨r,μ,hμ,weighted,hb',hr,hc⟩ := anchorParameters P V ν p hn hν hk hQ hb
  have hm := moment_bounds r n (zero_lt_one.trans_le hQ)
  refine jointLP_of_size P V he he' μ hμ weighted hn _ _ hν ht
    ((by decide : 0 < 2).trans_le hm.1) hc (precision_at he hq hQ) ?_
  exact (hC r n N Q ε S A I Z P V he he' μ hμ weighted hn hn₂ hN hi hs ha hz hq hQ hb').trans
    (anchor_size p C (by omega) hQ hr)

private theorem relax {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype Z] {P : Instance n A S I Z} {μ : I → ℝ}
    {p : Exponent} {ε u v : ℝ} (h : JointLP P μ p ε u) (hu : u ≤ v) :
    JointLP P μ p ε v := by
  obtain ⟨C,inst,hc,h⟩ := h
  exact ⟨C,inst,hc.trans hu,h⟩

private theorem enlarge {C D N : ℕ} {Q x y : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hy : 0 ≤ y) (hx : x ≤ 3 * y) (hc : 3*C ≤ D) :
    (2:ℝ)^(C * (Q*x)) * (N:ℝ)^C ≤ (2:ℝ)^(D * (Q*y)) * (N:ℝ)^D := by
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    (pow_le_pow_right₀ (by exact_mod_cast hN) (show C ≤ D by omega)) (by positivity)
    (by positivity)
  have he := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hc)
    (show 0 ≤ Q*y by positivity)
  push_cast at he
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ (C:ℝ) * Q by positivity)]

/-- Combine the two estimates at one instance. The parameter k is the number of positions
or an upper bound on the number of anchors at any one height. -/
theorem combineAt {C D N k n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I]
    [Fintype A] [Fintype Z] {P : Instance n A S I Z} {μ : I → ℝ}
    {p : Exponent} {ε Q y : ℝ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    (hy : min (rate p k Q) (freeRate p Q) ≤ y)
    (hs : beta p k Q ≤ Real.sqrt Q →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p k Q)) * (N:ℝ)^C))
    (hu : JointLP P μ p ε ((2:ℝ)^(D * (Q * logTwo (2*Q))) * (N:ℝ)^D)) :
    JointLP P μ p ε ((2:ℝ)^((↑(3*(C+D) : ℕ):ℝ) * (Q * y)) * (N:ℝ)^(3*(C+D))) := by
  have hn := zero_le_one.trans ((le_min (rate_one p k (zero_lt_one.trans_le hQ))
    (freeRate_one p hQ)).trans hy)
  rcases le_total (beta p k Q) (Real.sqrt Q) with hb|hb
  · have hr := (le_min le_rfl (small_rate hQ hb)).trans hy
    exact relax (hs hb) (enlarge hN hQ hn (by linarith) (by omega))
  have hr : logTwo (2*Q) ≤ 3 * min (rate p k Q) (freeRate p Q) := by
    rcases min_choice (rate p k Q) (freeRate p Q) with e|e <;> rw [e]
    · exact (uniform_rate hQ hb).2
    exact (uniform_rate hQ (large_capped hQ hb)).2
  exact relax hu (enlarge hN hQ hn (by linarith) (by omega))

/-- The same guarantee using a bound k on distinct anchors per height. -/
abbrev EndpointBound (R : Exponent → ℕ → ℝ → ℝ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n k N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      HeightCap P.query (Scale.levels P V) k →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * R p k Q)) * (N:ℝ)^C)

theorem endpoint_bound (hu : Uniform) (R : Exponent → ℕ → ℝ → ℝ)
    (hr : ∀ p k Q, 1 ≤ Q → min (rate p k Q) (freeRate p Q) ≤ R p k Q) :
    EndpointBound R := by
  obtain ⟨C,hC⟩ := small
  obtain ⟨D,hD⟩ := hu
  refine ⟨3*(C+D),?_⟩
  intro p n k N Q ε S A I Z _ _ _ _ _ P V he he' μ hμ ht hn hN hi hs ha hz hq hQ hk
  exact combineAt (by omega) hQ (hr p k Q hQ)
    (hC p n k N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ hk)
    (hD p n N Q ε S A I Z P he he' μ hμ ht hn hN hi hs ha hz hq hQ)

theorem endpoints (hu : Uniform) : EndpointBound rate :=
  endpoint_bound hu rate (fun _ _ _ _ => min_le_left ..)

theorem prescribed (hu : Uniform) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      ∀ B : Finset (Fin (n+1)), (∀ i, (P.query i).a ∈ B ∧ (P.query i).b ∈ B) →
      JointLP P μ p ε ((2:ℝ)^(C * (Q * rate p B.card Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := endpoints hu
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ B hb
  obtain ⟨V⟩ := Scale.reduce P (by omega) he he'
  exact hC p n B.card N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ
    (HeightCap.prescribed _ _ B hb)

theorem query_count (hu : Uniform) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q ε : ℝ)
      (S A I Z : Type) [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z]
      (P : Instance n A S I Z)
      (_hε : 0 < ε) (_hε' : ε ≤ 1) (μ : I → ℝ) (_hμ : ∀ i, 0 < μ i) (_hs : ∑ i, μ i = 1),
      2 ≤ n → n ≤ N → Fintype.card I ≤ N → Fintype.card S ≤ N →
      Fintype.card A ≤ N → Fintype.card Z ≤ N → 1/ε ≤ Q → 1 ≤ Q →
      JointLP P μ p ε
        ((2:ℝ)^(C * (Q * rate p (min (n+1) (2 * Fintype.card I)) Q)) * (N:ℝ)^C) := by
  obtain ⟨C,hC⟩ := endpoints hu
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ
  obtain ⟨V⟩ := Scale.reduce P (by omega) he he'
  exact hC p n _ N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ
    (HeightCap.automatic _ _)

theorem arbitrary_length (hu : Uniform) : SizeBound (fun p _ Q => freeRate p Q) := by
  obtain ⟨C,hC⟩ := endpoint_bound hu (fun p _ Q => freeRate p Q)
    (fun _ _ _ _ => min_le_right ..)
  refine ⟨C,?_⟩
  intro p n N Q ε S A I Z _ _ _ _ _ P he he' μ hμ ht hn hN hi hs ha hz hq hQ
  obtain ⟨V⟩ := Scale.reduce P (by omega) he he'
  exact hC p n _ N Q ε S A I Z P V he he' μ hμ ht hn hN hi hs ha hz hq hQ
    (HeightCap.automatic _ _)

end
end IntervalSums.Corollary
