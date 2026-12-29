/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramMarginalKeys
public import IntervalSums.GramReadyClosed
public import IntervalSums.GramInputReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Each tuple count is observable in both main tables

The seed for the compressed table can be fixed arbitrarily. The empty
script accepts every pair of endpoints, so that exactly one skeleton
contributes for an occupied tuple.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Finset Flow Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.GridFit Upper.Uniform

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

noncomputable section

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [Fintype (Legal (base P V k))] [DecidableEq (Choice P V k)]
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (hn : 0 < n)
    (T : ℕ → ℕ → ℚ) (hk : Full.cap m ≤ k)

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

omit [Fintype (Legal (base P V k))] in
private theorem gated_count (v : Tuple) (g : Test Tuple) (p : FramePlan n m M 16)
    (ω : Ω) (z : ℝ) (hg : 0 < ω.val.count v → (g.eval ω.val : ℝ) = z) :
    ((gated v g p.read p.omitted).eval ω.val : ℝ) = ω.val.count v * z := by
  have hh : ((test (occurrences v)).eval ω.val : ℝ) = ω.val.count v :=
    occurrences_value _ _
  rw [gated,Test.eval_both,Test.eval_both,Rat.cast_mul,Rat.cast_mul,hh,
    FramePlan.omitted_value,Rat.cast_one,mul_one]
  rcases (ω.val.total_nonneg (fun _ => ite_nonneg zero_le_one le_rfl) :
    0 ≤ ω.val.count v).eq_or_lt with hz|hp
  · change 0 = ω.val.count v at hz
    rw [← hz,zero_mul,zero_mul]
  rw [hg hp]

private theorem indicator_congr (p q : Prop) [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1:ℝ) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · rw [if_pos hp,if_pos (h.mp hp)]
  · rw [if_neg hp,if_neg (mt h.mpr hp)]

include hn hk

theorem full_counts (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j)
    (Q : FullPlan n m M Tuple) :
    Counts P V (fullMain Q (Position.localGate (Position.ordinary T))) := by
  let key := fun v : Tuple => (legalPlacement P V μ hμ weighted hn m v).choose M
  refine Counts.byKey P V _ key (fun v w => ⟨v,w,(Q v w).omitted⟩) ?_
  intro v w ω
  apply gated_count P V v _ (Q v w) ω
  intro hv
  refine (fullGate_value P V μ hμ weighted hn m M T ht hk v w ω hv).trans ?_
  exact @indicator_congr _ _ _ (Classical.propDecidable _) Iff.rfl

theorem compressed_counts (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ false).T h j)
    (Q : CodedPlan n m M Tuple) :
    Counts P V (codedMain Q (Position.codedGate (Position.compressed T M))) := by
  let key (v : Tuple) (ω : Ω) :=
    skeleton (e := 16) ((legalPlacement P V μ hμ false hn m v).choose M ω)
  let s := Classical.arbitrary (ShortHeader.SeedAt n m)
  let e : Location m 16 × Bool → Script (Uniform.scale n m) (Uniform.scale n m) :=
    fun _ _ => Request.empty _
  refine Counts.byKey P V _ key (fun v w => ⟨s,e,v,w,(Q v w).omitted⟩) ?_
  intro v w ω
  apply gated_count P V v _ (Q v w) ω
  intro hv
  refine (compressedGate_value P V μ hμ hn m M T ht hk v w s e ω hv).trans ?_
  have hall (j : Location m 16 × Bool) (y : Comparison.Number (Uniform.digits n)) :
      Script.accepts s (e j) y := empty_accepts _ _
  exact @indicator_congr _ _ _ (Classical.propDecidable _) ⟨fun h => h.1.symm,fun h => ⟨h.symm,fun j => hall j _⟩⟩

end
end IntervalSums.TurnRead.Physical.Build.Closed
