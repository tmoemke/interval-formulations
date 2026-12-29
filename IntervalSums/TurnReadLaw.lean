/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnReadExact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling all anchor shifts on the interval grammar

Fix one decorated derivation per word and shift. Every signed combination
of the averaged tuple counts with mass one and nonnegative coordinates
has a single sampler satisfying all shift inequalities at all cuts, while
preserving the signed letter marginals.
-/
namespace IntervalSums.TurnRead
open Classical Flow Flow.System Signed Signed.ShiftRows
noncomputable section

set_option synthInstance.maxSize 2048

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (k : ℕ)
    (hε : 0 < ε) (hε' : ε ≤ 1)

abbrev Choice := Decorated.Tuple P (Ordinary.integerTable P V) (ε/8) V.H
  (Scale.digits ε) (rules k)

def pick (z : AcceptedWord P × Fin (2^V.H)) : Flow.Tree (Choice P V k) :=
  (exact P V k hε hε' z.1.property z.2).choose

def truth (ω : AcceptedWord P) : Law (Flow.Tree (Choice P V k)) :=
  Law.mix (weights V.H ω) (nonneg V.H ω) (fun i => Law.pure (pick P V k hε hε' (ω,i)))

variable [Fintype A] [Fintype S] (p : AcceptedWord P → ℝ)

def rows (ω : AcceptedWord P) (t : Choice P V k) :=
  (truth P V k hε hε' ω).avg (fun x => x.count t)

theorem sample (hp : ∑ ω, p ω = 1) (hm : Positive p (rows P V k hε hε')) :
    ∃ L : Law (Flow.Tree (Choice P V k)), L.Normal ∧ L.Supports (base P V k).Accepted ∧
      (∀ f, L.avg (Flow.Tree.total f) =
        eval p (fun ω => (truth P V k hε hε' ω).avg (Flow.Tree.total f))) ∧
      (∀ ia, L.avg (Flow.Tree.total (fun t => Ordinary.indicator ia (Decorated.base t))) =
        eval p (fun ω => letters ω.val ia)) ∧
      ∀ (t : Fin (n+1)) (h : ℕ), h ≤ V.H+1 → ∀ K ≤ k,
        ShiftInequalities (spread (weights V.H) p)
          (center (fun ω => (Scale.ranks P V ω.val).r t)) V.H h K ∧
        ShiftInequalities L.weight (fun i => rank (L.draw i) t) V.H h K := by
  let d := pick P V k hε hε'
  let W := truth P V k hε hε'
  have spec (z : AcceptedWord P × Fin (2^V.H)) :
      (base P V k).Accepted (d z) ∧
      (∀ ia, (d z).total (fun t => Ordinary.indicator ia (Decorated.base t)) = letters z.1.val ia) ∧
      ∀ t, rank (d z) t = (Scale.ranks P V z.1.val).r t + z.2.val :=
    (exact P V k hε hε' z.1.property z.2).choose_spec
  have hn (ω) : (W ω).Normal :=
    Law.mix_normal _ _ _ (normal V.H ω) (fun _ => by simp [Law.Normal])
  have hs (ω) : (W ω).Supports (base P V k).Accepted :=
    Law.mix_support _ _ _ (fun i _ _ _ => (spec (ω,i)).1)
  have hc : ∀ t, 0 ≤ signedTuples p W t := hm
  let F := signed_feasible_of_separate p W (separated (rules k)) hp hn hs hc
  have hf (f) : F.law.avg (Flow.Tree.total f) = eval p (fun ω => (W ω).avg (Flow.Tree.total f)) :=
    (F.avg_total f).trans (signed_total p W f)
  refine ⟨F.law,F.normal,F.supports,hf,?_,?_⟩
  · intro ia
    rw [hf]
    apply congrArg (eval p)
    funext ω
    change (Law.mix (weights V.H ω) (nonneg V.H ω) (fun i => Law.pure (d (ω,i)))).avg _ = _
    simp only [Law.mix_avg,Law.pure_avg,fun i => (spec (ω,i)).2.1 ia,← Finset.sum_mul,
      normal,one_mul]
  · intro t h hh K hk
    refine Signed.ShiftRows.canonical (G := base P V k) (K := K) (h := h) (H := V.H)
      p (fun ω => (Scale.ranks P V ω.val).r t) (fun z => Law.pure (d z))
      (fun z => Law.pure_avg _ (fun _ => (1:ℝ))) F (fun y => rank y t)
      (fun g => Decorated.observe (localRead id h t.val g)) hp
      (fun _ hx g => read id t g (carries k) hk hh hx) ?_
    intro z j _ g
    change (d z).total _ = _
    rw [read id t g (carries k) hk hh (spec z).1,(spec z).2.2]
    rfl

end
end IntervalSums.TurnRead
