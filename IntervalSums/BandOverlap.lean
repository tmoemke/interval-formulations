/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Overlapping
public import IntervalSums.BandSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Overlapping lists with a rule for each mark

All lists see the same execution on their union. Decompose a request
according to the active comparisons in each list. The local bounds are
charged before the union, even if a comparison is used by several lists.
The LP family does not contain the descriptor rules as indices.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} [Fintype I]
    (p : Fin x.size → Rule d) (t : Seed U hU) (F : Scale x m a b s)
    (A : Caps I a) (K : I → Finset (Fin x.size))

/-- The mask of active names in one list can be read from the same
replies as the mask for the whole union. -/
theorem covered (hK : Within A K) (hn : (combined K).card ≤ s)
    (D : Finset (Budget.Name x.size (walks s b) × Slot (steps U)))
    (z : Replies x.size (walks s b) U) :
    record ((search p t F (combined K) hn).ask (Nat.clog 2 U)) D z ∈
      Padding.family (packets x s b U A) := by
  let c := search p t F (combined K) hn
  let f := feed x p t z
  let used (i : I) := Budget.active (walks s b) (x.selected 0 m (K i) f)
  have visible (i) (j) (hj : j ∈ used i) : j ∈ Budget.active (walks s b) (c.lengths z) := by
    have hu : j.1 ∈ x.kept (K i) := by
      by_contra he
      simp [used,Budget.active,selected,he] at hj
    have hv := (kept_combined K j.1).mpr ⟨i,hu⟩
    simpa [used,Budget.active,selected,c,search,f,hu,hv] using hj
  apply Padding.mem_family.mpr
  apply mem_overlay _ _ (fun i => used i ×ˢ univ)
  · intro j hj
    have hi : j.1 ∈ Budget.active (walks s b) (c.lengths z) := by
      by_contra hi
      apply hj
      change Padding.strip (record (c.ask (Nat.clog 2 U)) D z) j = none
      by_cases hj' : j ∈ D <;> simp [Padding.strip,record,hj',Budget.Cut.ask,hi]
    have hu : j.1.1 ∈ x.kept (combined K) := by
      by_contra hn'
      simp [Budget.active,c,search,selected,hn'] at hi
    obtain ⟨i,he⟩ := (kept_combined K _).mp hu
    refine ⟨i,mem_product.mpr ⟨?_,mem_univ _⟩⟩
    simpa [used,Budget.active,selected,c,search,f,he,hu] using hi
  intro i
  have hn' := x.selected_bound (K i) f F.height (Nat.zero_le m)
    (by simpa using F.span) (hK i) (A.pos i) (A.enough i)
  apply Budget.wide_member _ hn'
  · apply le_trans _ (x.kept_bound (K i) F.height (hK i) (A.pos i) (A.enough i))
    apply card_le_card
    intro j hj
    by_contra h
    simpa [selected,h] using (mem_filter.mp hj).2
  · intro j hj
    have hi := visible i j hj
    convert script_mem (Nat.clog 2 U) (c.tapes j) (c.choose z j) (row D j) (fun u => z (j,u)) using 1
    funext u
    rw [if_pos (mem_product.mpr ⟨hj,mem_univ u⟩)]
    change Padding.strip (record (c.ask (Nat.clog 2 U)) D z) (j,u) = _
    by_cases h : (j,u) ∈ D <;>
      simp [Padding.strip,record,h,Budget.Cut.ask,hi,Search.run,queries]
  · intro j hj u
    exact if_neg (fun h => hj (mem_product.mp h).1)

variable {W : Table C} {zero : C}
    {entry : Budget.Entry x.size (walks s b) (steps U) → C}

/-- First expose a smaller selection with its ancestors. This works for
any table family containing each partial record of the larger execution. -/
theorem marginal_of_covered {V : Finset (Budget.Entry x.size (walks s b) (steps U))}
    (hz : W.mass zero = 0) (hw : Allows W entry V)
    {L : Finset (Fin x.size)} (hn : L.card ≤ s)
    (hc : ∀ D z, record ((search p t F L hn).ask (Nat.clog 2 U)) D z ∈ Padding.family V)
    (J : Finset (Fin x.size)) (hj : J ⊆ L) (z : Replies x.size (walks s b) U) :
    (∑ y ∈ completions (viewSlots x s b U J) z,
      W.mass (Padding.pack 0 entry zero
        (record ((search p t F L hn).ask (Nat.clog 2 U)) univ y))) =
    W.mass (Padding.pack 0 entry zero
      (record ((search p t F J ((card_le_card hj).trans hn)).ask (Nat.clog 2 U))
        (viewSlots x s b U J) z)) := by
  let c := search p t F L hn
  refine Eq.trans (Padding.marginal 0 hz hw (c.causal_ask _) c.decreases hc
    (s := viewSlots x s b U J) (c.closed (closed p t F L J hn)) z) ?_
  refine congrArg (fun r => W.mass (Padding.pack 0 entry zero r)) ?_
  funext i
  by_cases hi : i ∈ viewSlots x s b U J
  · have h1 := (mem_product.mp (mem_product.mp hi).1).1
    have h2 := x.kept_mono hj h1
    simp only [record,if_pos hi,Budget.Cut.ask,Budget.active,mem_filter,c,search,
      selected,if_pos h1,if_pos h2,Search.run,queries]
  · simp [record,hi]

theorem marginal (hz : W.mass zero = 0) (hw : Allows W entry (packets x s b U A))
    (hK : Within A K) (hn : (combined K).card ≤ s)
    (J : Finset (Fin x.size)) (hj : J ⊆ combined K)
    (z : Replies x.size (walks s b) U) :
    (∑ y ∈ completions (viewSlots x s b U J) z,
      W.mass (Padding.pack 0 entry zero
        (record ((search p t F (combined K) hn).ask (Nat.clog 2 U)) univ y))) =
    W.mass (Padding.pack 0 entry zero
      (record ((search p t F J ((card_le_card hj).trans hn)).ask (Nat.clog 2 U))
        (viewSlots x s b U J) z)) :=
  marginal_of_covered p t F hz hw hn (covered p t F A K hK hn) J hj z

end
end IntervalSums.Comparison.Pivot.Band
