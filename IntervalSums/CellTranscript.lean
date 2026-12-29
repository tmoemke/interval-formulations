/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A comparison transcript restricted to one named cell

Once the header and cell are fixed, the bin boundaries are fixed.
The other names in the description can still affect the answers at
ancestors. We keep those answers in the transcript.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Batch Anchor.Search Requests Flow.Transcript Adaptive
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {Z I C : Type}
    [Nonempty Z] [Fintype I] (G : Cells Z m d) (A : Admission x Z)
    (u : G.Descriptor A univ) (α r : I → ℝ)
    (F : Scale x m a b s) (hk : (univ : Finset (Fin x.size)).card ≤ s)
    (L : ∀ t : Seed U hU, SourceRaw C x s b d t (G.name A univ u))
    (c : Z) (hc : c ∈ G.used A u) (he : G.first c + G.n c ≤ x.size)

def localRule := G.rule (G.charges α r) (fun _ => r) c

def localBins := G.bins (G.charges α r) (fun _ => r) c

theorem rule_at (i : Fin (G.n c)) :
    G.sourceRules A u α r (G.enumerate A u c hc he i) = G.localRule α r c :=
  congrArg (G.rule (G.charges α r) (fun _ => r)) (G.enumerate_name A u c hc he i)

include hk in
theorem rule_indices (j : Fin x.size) (hj : j ∈ x.kept univ)
    (hr : G.sourceRules A u α r j = G.localRule α r c) :
    ∃ i, G.enumerate A u c hc he i = j := by
  let i : Fin (G.n c) := ⟨0,G.pos c⟩
  have hu : G.first (G.name A univ u j) = G.first c := congrArg Rule.start hr
  have en := G.enumerate_name A u c hc he i
  have hh := G.name_eq _ (G.visible A s) hk u hj (x.subset_kept _ (mem_univ _))
    (hu.trans (congrArg G.first en).symm)
  exact G.enumerate_all A u c hc he j (hh.trans en)

variable (t : Seed U hU) (z : Replies x.size (walks s b) U)

def localView : Clipped (G.localBins α r c) t (G.n c) :=
  clipped (G.sourceRules A u α r) F hk
    ((L t).group (G.enumerate A u c hc he) c (G.enumerate_name A u c hc he)) z
    (G.ordered _ _ _ (G.visible A s) univ hk u) (G.localRule α r c) (G.localBins α r c)
    (fun _ => x.subset_kept _ (mem_univ _)) (G.rule_at A u α r c hc he)
    (G.rule_indices A u α r hk c hc he) rfl rfl

theorem local_proxy (i : Fin (G.n c)) :
    proxy x (G.sourceRules A u α r) t m z (G.enumerate A u c hc he i) =
      G.V c ((G.localBins α r c).cut ((G.localView A u α r F hk L c hc he t z).guess i)) :=
  clipped_proxy (G.sourceRules A u α r) F hk
    ((L t).group (G.enumerate A u c hc he) c (G.enumerate_name A u c hc he)) z
    (G.ordered _ _ _ (G.visible A s) univ hk u) (G.localRule α r c) (G.localBins α r c)
    (fun _ => x.subset_kept _ (mem_univ _)) (G.rule_at A u α r c hc he)
    (G.rule_indices A u α r hk c hc he) rfl rfl rfl i

theorem local_weight (i : Fin (G.n c)) (y : Number d) :
    (∑ z, (G.localView A u α r F hk L c hc he t z).w i y) =
      (L t).W.mass ((L t).single (G.enumerate A u c hc he i) y (blank _ _ _)) := by
  let p := G.sourceRules A u α r
  let q := search p t F univ hk
  exact Padding.total 0 (L t).hz ((L t).legal _ y)
    (q.causal_ask (Nat.clog 2 U)) q.decreases (q.cover_sparse (thin p t F univ hk) _)

theorem local_charge :
    (∑ i, (G.localView A u α r F hk L c hc he t z).charge (G.charges α r c) r (G.V c) i) =
      ∑ j with G.name A univ u j = c, G.loss A u α r F hk L t z j := by
  rw [← G.sum_cell A u c hc he (G.loss A u α r F hk L t z)]
  refine sum_congr rfl fun i _ => ?_
  unfold loss
  rw [G.local_proxy A u α r F hk L c hc he t z i]
  simp_rw [G.enumerate_name A u c hc he i, G.same_mismatch α r c]
  rfl

end
end IntervalSums.Comparison.Pivot.Band.Cells
