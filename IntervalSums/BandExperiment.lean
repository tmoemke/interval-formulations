/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Experiment
public import IntervalSums.BandCondition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conditional proxy experiments from table entries

The descriptor and padded transcript determine one entry of the original
table. The factor only tests the earlier observation. After fixing the
entries for other sources, a section of a joint table can use the same
experiment whenever it gives the masses of another valid row system.
-/
namespace IntervalSums.Comparison.Pivot.Band.Observation
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C C' : Type}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H : Finset (Fin x.size)} (L : Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)
    (E : Observation H s b U D)

def code (J : Finset (Fin x.size)) (u : D J) (z : Replies x.size (walks s b) U) : C :=
  if hj : J.card ≤ s then
    Padding.pack 0 (L.entry J u) L.zero (record (readout t F (P J u) J hj) univ z)
  else L.zero

theorem code_mass (J : Finset (Fin x.size)) (u : D J) (z : Replies x.size (walks s b) U) :
    L.W.mass (code L t F P J u z) = wt L t F P J u z := by
  unfold code wt
  split
  · rfl
  exact L.hz

omit [∀ K, Fintype (D K)] in
theorem record_bounds {J : Finset (Fin x.size)} (hj : J.card ≤ s) (u : D J)
    (z : Replies x.size (walks s b) U) :
    let r := Padding.strip (record (readout t F (P J u) J hj) univ z)
    r ∈ available x s b U ∧ ∀ j ∉ viewSlots x s b U J, r j = none := by
  exact mem_filter.mp (Padding.mem_family.mp
    (covered_visible (p := P J u) t F hj univ z))

theorem code_cases {J : Finset (Fin x.size)} (hj : J.card ≤ s) (u : D J)
    (z : Replies x.size (walks s b) U) :
    code L t F P J u z = L.zero ∨ ∃ r ∈ available x s b U,
      (∀ j ∉ viewSlots x s b U J, r j = none) ∧ code L t F P J u z = L.entry J u r := by
  rw [code,dif_pos hj,Padding.pack]
  split
  · have h := record_bounds t F P hj u z
    exact Or.inr ⟨_,h.1,h.2,rfl⟩
  exact Or.inl rfl

def experiment : Multi.Experiment (Fin x.size) C where
  ord := x.leftOf
  allows K := K.card ≤ s - H.card
  Ω K := Σ _ : D (H ∪ K), Replies x.size (walks s b) U
  finite _ := inferInstance
  code K z := code L t F P (H ∪ K) z.1 z.2
  factor K z := E.keep L K z.1 z.2
  pos _ _ := E.pos _ _
  value K z := proxy x (P (H ∪ K) z.1) t m z.2

theorem mean_eq (K) (f : (Fin x.size → ℝ) → ℝ) :
    (E.experiment L t F P).mean L.W.mass K f =
      (FiberLaw.μ (E.rows L t F P) K).avg f := by
  rw [FiberLaw.avg]
  simp only [Multi.Experiment.mean,experiment,Fintype.sum_sigma,code_mass,
    rows,FiberLaw.outcomes,Law.avg,weight]

theorem good (hc : L.Coherent) (hp : Local L P) (hs : Sorted x m s P) (hh : H.card ≤ s) :
    (E.experiment L t F P).Good L.W.mass where
  nonneg := L.W.nonneg
  consistent := by
    intro K J sub hk hj f hf
    rw [E.mean_eq,E.mean_eq]
    exact (E.family L t F P hc hp hs hh).consistent sub hk hj f hf
  ordered := by
    intro K hk z hz
    apply (E.family L t F P hc hp hs hh).ordered K hk z
    change 0 < L.W.mass (code L t F P (H ∪ K) z.1 z.2) * E.keep L K z.1 z.2 at hz
    rw [code_mass] at hz
    exact hz

theorem mean_one (hc : L.Coherent) (hp : Local L P) (hs : Sorted x m s P) (hh : H.card ≤ s) :
    (E.experiment L t F P).mean L.W.mass ∅ (fun _ => 1) = E.total L t F P := by
  rw [E.mean_eq]
  exact E.total_mass L t F P hc hp hs hh

variable (w : C → ℝ) (L' : Rows C' x s b U D)
    (P' : ∀ K, D K → Fin x.size → Rule d) (E' : Observation H s b U D)

/-- Transfer consistency and order from a matching section. Equality of
the masses of the codes suffices, even if the entry types differ. -/
theorem good_of (hc : L'.Coherent) (hp : Local L' P') (hs : Sorted x m s P') (hh : H.card ≤ s)
    (hn : ∀ c, 0 ≤ w c)
    (hw : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ u z,
      w (code L t F P (H ∪ K) u z) = L'.W.mass (code L' t F P' (H ∪ K) u z))
    (hf : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ u z, E.keep L K u z = E'.keep L' K u z)
    (hv : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ u (z : Replies x.size (walks s b) U),
      proxy x (P (H ∪ K) u) t m z = proxy x (P' (H ∪ K) u) t m z) :
    (E.experiment L t F P).Good w := by
  have g := E'.good L' t F P' hc hp hs hh
  have he (K : Finset (Fin x.size)) (hk : K.card ≤ s - H.card) (f : (Fin x.size → ℝ) → ℝ) :
      (E.experiment L t F P).mean w K f = (E'.experiment L' t F P').mean L'.W.mass K f := by
    simp only [Multi.Experiment.mean,experiment,hw K hk,hf K hk,hv K hk]
  refine ⟨hn,?_,?_⟩
  · intro K J sub hk hj f h
    rw [he K hk,he J hj]
    exact g.consistent sub hk hj f h
  intro K hk z hz
  simp only [experiment,hw K hk,hf K hk] at hz
  simp only [experiment,hv K hk]
  exact g.ordered K hk z hz

/-- Sufficient original row equalities for a fixed choice of all other
sources. Only available records at admissible descriptors are used. -/
theorem good_section (hc : L'.Coherent) (hp : Local L' P) (hs : Sorted x m s P) (hh : H.card ≤ s)
    (hn : ∀ c, 0 ≤ w c) (hz : w L.zero = 0)
    (hr : ∀ J : Finset (Fin x.size), J.card ≤ s → ∀ u, ∀ r ∈ available x s b U,
      (∀ j ∉ viewSlots x s b U J, r j = none) → w (L.entry J u r) = L'.W.mass (L'.entry J u r))
    (hf : ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ u : D (H ∪ K),
      L.forget (show H ⊆ H ∪ K from subset_union_left) u =
      L'.forget (show H ⊆ H ∪ K from subset_union_left) u) :
    (E.experiment L t F P).Good w := by
  apply E.good_of L t F P w L' P E hc hp hs hh hn
  · intro K hk u z
    have hj := room hh hk
    have h := record_bounds t F P hj u z
    simp only [code,dif_pos hj,Padding.pack]
    split
    · exact hr _ hj u _ h.1 h.2
    exact hz.trans L'.hz.symm
  · intro K hk u z
    rw [keep,keep,hf K hk]
  exact fun _ _ _ _ => rfl

end
end IntervalSums.Comparison.Pivot.Band.Observation
