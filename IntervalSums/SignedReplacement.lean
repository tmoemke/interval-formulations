/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedLists
public import IntervalSums.CatalogueRound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing the terminal score under the canonical sampler

The projected tree in the replacement estimate must come from the
same enlarged law that decodes the word. Keeping that law explicit
allows the bound to be used in the second estimate of a rounding plan.
-/
namespace IntervalSums.Signed
open Finset Classical Flow Flow.System
noncomputable section

variable {S T U V B I : Type} [Fintype S] [DecidableEq S] [Fintype T]
    [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B] [Fintype I]
    {H : System S T} {G : System U V} {ρ : S → ℝ} {a : T → ℝ}
    (h : H.Feasible ρ a) (p : Projection H G) (q : Grouping H B)
    (c : I → Computation T V) (start discard : I → V → ℝ)

def intended (x : Flow.Tree T) :=
  ∑ i, (x.map p.tuple).accumulate (c i).intended

def price (t : T) := ∑ i, (start i (p.tuple t) + discard i (p.tuple t))

theorem canonical_bound (hs : ∀ i, Sampled p q h (c i) (start i) (discard i))
    (score : T → ℝ) (he : ∀ t, score t = ∑ i, (c i).terminal t) :
    |h.law.avg (Flow.Tree.total score) - h.law.avg (intended p c)| ≤
      h.law.avg (Flow.Tree.total (price p start discard)) := by
  have hb (i) :
      |(∑ t, a t * (c i).terminal t) -
        h.law.avg (fun x => (x.map p.tuple).accumulate (c i).intended)| ≤
      ∑ v, push p.tuple a v * (start i v + discard i v) :=
    (c i).bound p q h ⟨(hs i).no_input,centered_of_copy h q (hs i).selection,
      local_of_observation h p (hs i).initial,local_of_observation h p (hs i).renewal⟩
  rw [h.avg_total,h.avg_total]
  unfold intended price
  rw [Law.avg_sum]
  simp only [he,mul_sum]
  rw [sum_comm (s := (univ : Finset T)),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hb i).trans_eq ?_)
  simp_rw [push_test]
  exact sum_comm

theorem terminal_bound (hs : ∀ i, Sampled p q h (c i) (start i) (discard i))
    (score : T → ℝ) (he : ∀ t, score t = ∑ i, (c i).terminal t)
    (trueScore : Flow.Tree T → ℝ) (e r : ℝ)
    (hd : h.law.avg (intended p c) ≤ h.law.avg trueScore + e)
    (hc : h.law.avg (Flow.Tree.total (price p start discard)) ≤ r) :
    h.law.avg (Flow.Tree.total score) ≤ h.law.avg trueScore + (e+r) := by
  have hz := (le_abs_self _).trans ((canonical_bound h p q c start discard hs score he).trans hc)
  linarith

end
end IntervalSums.Signed
