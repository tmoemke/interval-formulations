/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndResult
public import IntervalSums.CorollaryParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Time and space at the endpoint rate -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192


open Multitape SumProgram TurnRead.Physical

theorem mono (p : Mixed.Exponent) {K B : ℕ} (h : K ≤ B)
    {Q : ℝ} (hQ : 0 < Q) (N c : ℕ) :
    Candidates.cappedBound p K N Q c ≤ Candidates.cappedBound p B N Q c := by
  have hg := beta_nonneg p K hQ
  have hy : 0 ≤ min (beta p K Q) Q := le_min hg hQ.le
  have he : cappedRate p K Q ≤ cappedRate p B Q :=
    log_mono (by linarith : 0 < 2 + min (beta p K Q) Q)
      (add_le_add le_rfl (min_le_min (HeightCap.beta_mono p hQ h) le_rfl))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hQ.le)
        (Nat.cast_nonneg c))) (by positivity)

section
variable {S A I Z : Type} {n K B : ℕ} {p : Request S A I Z n}
    [Fintype S] [Fintype A] [Fintype I] [Nonempty I] [Fintype Z]
    [DecidableEq A] [DecidableEq Z] {out : Tape} {c : ℕ} {q : Prog}

/-- The output, the time bound, and the space bound for every prefix. -/
def Run (p : Request S A I Z n) (K : ℕ) (q : Prog) (c : ℕ) :=
  let tm := compile q.machine
  let src := setup (q.start, streams p.input [])
  let T := Candidates.cappedBound p.power.real K p.L (1/(p.ε:ℝ)) c
  ∃ out, Result p K out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
    ∃ w, tm.Halts j src (setup (w,streams out [])) ∧
      ∀ b ≤ j, ∀ e, tm.run b src = some e →
        (space e.2:ℝ) ≤ p.input.length + 4*T + 4

theorem Run.mono (h : Run p K q c) (hb : K ≤ B) : Run p B q c := by
  obtain ⟨y,⟨M,hy,ha,hs⟩,j,hj,w,hw,hc⟩ := h
  have he : 0 < 1 / (p.ε:ℝ) := by have := p.he; positivity
  have ht := Endpoint.mono p.power.real hb he p.L c
  refine ⟨y,⟨M,hy,ha,hs.trans (Endpoint.mono _ hb he _ _)⟩,j,hj.trans ht,w,hw,
    fun b hbj e hrun => ?_⟩
  exact (hc b hbj e hrun).trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)
end

variable {ι : Type} {R n K : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (Z i)]

def cost (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) (K : ι → ℕ) (i : ι) :=
  budget (p i).input (n i) (choice p K i) (p i).ε

theorem finish {out : ι → Tape}
    (h : PT (cost p K) (fun i => (p i).input) out)
    (ho : ∀ i, Result (p i) (K i) (out i)) :
    ∃ (q : Prog) (c : ℕ), ∀ i, Run (p i) (K i) q c := by
  obtain ⟨q,c,hq⟩ := GramLP.tapes (p := choice p K)
    (fun i => (p i).size_n) (fun i => (p i).he) (fun i => (p i).h1) h
  refine ⟨q,4*c,fun i => ?_⟩
  obtain ⟨j,hj,w,hw,hc⟩ := hq i
  have ht := transfer (p i).power (n i) (K i) ((one_le_div (p i).he).mpr (p i).h1)
    (show 1 ≤ (p i).L by unfold Request.L; omega) c
  rw [Rat.cast_div,Rat.cast_one] at ht
  refine ⟨out i,ho i,j,hj.trans ht,w,hw,fun b hb e hr => ?_⟩
  exact (hc b hb e hr).trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end
end IntervalSums.Machine.GramLP.Endpoint
