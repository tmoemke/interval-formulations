/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramMarginalFrames
public import IntervalSums.UniformBinRecord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering counts by summing over the header

For a fixed tuple and an occupied occurrence, exactly one header is
selected. In the compressed table we use one fixed seed and ask no
questions, so only the skeleton is tested.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

noncomputable section

variable {n k : ℕ} {S A I Z C D : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [Fintype (Legal (base P V k))] [DecidableEq (Choice P V k)]
    (X : C → Test (Choice P V k))

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

theorem Counts.extend (hc : Counts P V X) (Y : D → Test Tuple) :
    Counts P V (Sum.elim X Y) :=
  fun t s hp => hc t s (fun j => hp (.inl j))

theorem Counts.byKey {W : Type} [Fintype W] (key : Tuple → Ω → W)
    (j : Tuple → W → C)
    (he : ∀ t w (ω : Ω), ((X (j t w)).eval ω.val : ℝ) =
      ω.val.count t * (if w = key t ω then 1 else 0)) :
    Counts P V X := by
  intro t
  have hh : (fun ω : Ω => ω.val.count t) =
      fun ω => ∑ w, measurements P V X ω (j t w) := by
    funext ω
    change ω.val.count t = ∑ w, ((X (j t w)).eval ω.val : ℝ)
    simp only [he,← mul_sum,Finset.sum_ite_eq',mem_univ,if_true,mul_one]
  rw [hh]
  exact Observable.sum (fun w ω => measurements P V X ω (j t w))
    (fun w => Observable.entry _ (j t w))

theorem empty_accepts {U r d : ℕ} {hu : 0 < U} (s : Comparison.Seed U hu)
    (y : Comparison.Number d) :
    Script.accepts s (r := r) (fun _ => Request.empty U) y :=
  fun _ => Request.empty_holds _ _

end
end IntervalSums.TurnRead.Physical.Build
