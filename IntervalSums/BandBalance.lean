/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State equations for the descriptor-dependent label laws

For one requested set K, conserve the original descriptor and probe
rows at the state. Only these rows occur in the corresponding moment.
The probes may vary with the descriptor, but their choice for a given
descriptor is the same at every incidence of the state.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {S J C I : Type} [DecidableEq S] [Fintype J]
    {G : System S J} {i : S}
    {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {q : I → ℕ}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    (L : J → Rows C x s b U D) (t : Seed U hU) (F : Scale x m a b s)
    (P : ∀ K, D K → Fin x.size → Rule d)
    {K : Finset (Fin x.size)}

/-- This condition on the original LP rows refers to no quantile or objective. -/
def Balanced (G : System S J) (i : S) (K : Finset (Fin x.size)) : Prop :=
  ∀ u : D K, ∀ r ∈ available x s b U, (∀ l ∉ viewSlots x s b U K, r l = none) →
    Conserved G i (fun j => (L j).W.mass ((L j).entry K u r))

theorem wt_balance (hk : K.card ≤ s) (h : Balanced L G i K)
    (u : D K) (z : Replies x.size (walks s b) U) :
    Conserved G i (fun j => wt (L j) t F P K u z) := by
  let r := record (readout t F (P K u) K hk) univ z
  simp only [wt,dif_pos hk]
  change Conserved G i (fun j => (L j).W.mass (Padding.pack 0 ((L j).entry K u) (L j).zero r))
  by_cases hv : Padding.valid 0 r
  · simp only [Padding.pack,if_pos hv]
    have hr := mem_filter.mp (Padding.mem_family.mp
      (covered_visible (p := P K u) t F hk univ z))
    exact h u _ hr.1 hr.2
  simp [Padding.pack,hv,Conserved,portSum,Rows.hz]

theorem avg_balance (hk : K.card ≤ s) (h : Balanced L G i K)
    (f : D K → (Fin x.size → ℝ) → ℝ) :
    Conserved G i (fun j => ∑ u, (measures (L j) t F P K u).avg (f u)) := by
  have hc := combine (G := G) (i := i)
    (fun u j => (measures (L j) t F P K u).avg (f u)) (fun _ => 1)
    (fun u => combine (fun z j => wt (L j) t F P K u z)
      (fun z => f u (proxy x (P K u) t m z)) (wt_balance L t F P hk h u))
  simpa only [mul_one] using hc

variable [Fintype I] (T : Thresholds x q) (hp : ∀ j, Local (L j) P)

def momentAt (j : J) := T.tests.joint (law (L j) t F P (hp j))

theorem moment_balance (hcap : Fintype.card I ≤ s)
    (u : Cut q) (h : Balanced L G i (T.tests.keys u)) :
    Conserved G i (fun j => momentAt L t F P T hp j u) := by
  have hk := (T.tests.keys_card u).trans hcap
  have hc := avg_balance L t F P hk h (fun _ z => ∏ l, T.tests.value l (u l) z)
  refine Eq.mpr (congrArg (Conserved G i) ?_) hc
  funext j
  exact FiberLaw.avg (measures (L j) t F P) (T.tests.keys u) (fun z => ∏ l, T.tests.value l (u l) z)

/-- Each cut vector needs just its own keys and their pivot paths. -/
theorem label_balance (hcap : 2 * Fintype.card I ≤ s)
    (h : ∀ u, Balanced L G i (T.tests.keys u)) (y : Label q) :
    Conserved G i (fun j => atom (momentAt L t F P T hp j) y) := by
  exact combine (fun u j => momentAt L t F P T hp j u)
    (fun u => ∏ l, Labels.coeff (y l) (u l))
    (fun u => moment_balance L t F P T hp (by omega) u (h u))

end
end IntervalSums.Comparison.Pivot.Band
