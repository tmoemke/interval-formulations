/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandConditionBalance
public import IntervalSums.BandOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An edge with several list budgets

Each tail of the label distribution uses one key per slot. The union
of those keys and the earlier verification request must decompose into
the allowed lists. It is enough to impose balance on the corresponding
edge packets, even when the tuple budget is larger.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {S J C I B : Type} [DecidableEq S] [Fintype J] [Fintype B]
    {G : System S J} {i : S}
    {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {q : I → ℕ}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H K : Finset (Fin x.size)} (L : J → Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)
    (A : Caps B a)

def EdgeBalance (G : System S J) (i : S) (K : Finset (Fin x.size)) : Prop :=
  ∀ u : D K, ∀ r ∈ visible x s b U K, r ∈ packets x s b U A →
    Conserved G i (fun j => (L j).W.mass ((L j).entry K u r))

theorem wt_edge (hk : K.card ≤ s)
    (fit : ∃ lists : B → Finset (Fin x.size), Within A lists ∧ combined lists = K)
    (h : EdgeBalance L A G i K) (u : D K) (z : Replies x.size (walks s b) U) :
    Conserved G i (fun j => wt (L j) t F P K u z) := by
  obtain ⟨lists,hl,rfl⟩ := fit
  let r := record (readout t F (P _ u) _ hk) univ z
  simp only [wt,dif_pos hk]
  change Conserved G i (fun j => (L j).W.mass (Padding.pack 0 ((L j).entry _ u) (L j).zero r))
  by_cases hv : Padding.valid 0 r
  · simp only [Padding.pack,if_pos hv]
    exact h u _ (Padding.mem_family.mp (covered_visible (p := P _ u) t F hk univ z))
      (Padding.mem_family.mp (covered (P _ u) t F A lists hl hk univ z))
  simp [Padding.pack,hv,Conserved,portSum,Rows.hz]

theorem Observation.edge [Fintype I] (E : Observation H s b U D)
    (hc : ∀ j, (L j).Coherent) (hp : ∀ j, Local (L j) P) (hs : Sorted x m s P)
    (hh : H.card ≤ s) (T : Multi.Thresholds x.leftOf q)
    (hcap : H.card + 2 * Fintype.card I ≤ s)
    (π : ∀ K : Finset (Fin x.size), D (H ∪ K) → D H)
    (he : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ j,
      (L j).forget (show H ⊆ H ∪ K from subset_union_left) = π K)
    (fit : ∀ v, ∃ lists : B → Finset (Fin x.size),
      Within A lists ∧ combined lists = H ∪ T.tests.keys v)
    (h : ∀ v, EdgeBalance L A G i (H ∪ T.tests.keys v)) :
    ∃ V : J → Law (Label q),
      (∀ j, moments (V j) = Multi.momentAt T (E.family (L j) t F P (hc j) (hp j) hs hh)) ∧
      (∀ j, (V j).avg (fun _ => 1) = E.total (L j) t F P) ∧
      ∀ f : Label q → ℝ, Conserved G i (fun j => (V j).avg f) := by
  let M (j : J) := E.family (L j) t F P (hc j) (hp j) hs hh
  have bal (v) : Conserved G i (fun j => Multi.momentAt T (M j) v) := by
    have hk := (T.tests.keys_card v).trans (show Fintype.card I ≤ s - H.card by omega)
    exact Multi.moment_balance_of_keys T M v
      (E.balanced_of_wt L t F P hc hp hs hh π (he _ hk)
        (wt_edge L t F P A (room hh hk) (fit v) (h v)))
  have hb (y : Label q) : Conserved G i (fun j => atom (Multi.momentAt T (M j)) y) :=
    combine (fun v j => Multi.momentAt T (M j) v)
      (fun v => ∏ l, Labels.coeff (y l) (v l)) bal
  choose V hm ht using fun j => E.joint (L j) t F P T (hc j) (hp j) hs hh hcap
  refine ⟨V,hm,ht,fun f => ?_⟩
  have h' := combine (fun y j => atom (Multi.momentAt T (M j)) y) f hb
  refine Eq.mpr (congrArg (Conserved G i) ?_) h'
  funext j
  rw [← inversion (V j),hm j]

end
end IntervalSums.Comparison.Pivot.Band
