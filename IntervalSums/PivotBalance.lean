/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conservation of the derived label laws

For a fixed state below the root, compare all tuples on the two sides.
Every moment of the label vector is a linear combination of masses for
records supported there. The coefficients of the combination agree on
the two sides. Inverting the moments proves conservation of every atom.
-/
namespace IntervalSums.Comparison.Pivot
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive Labels
noncomputable section

variable {S J C I : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    {G : System S J} {ρ : S → ℝ} {i : S}
    {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {q : I → ℕ}
    {W : Table C} {zero : C}
    {all : S → Finset (Budget.Name x.size (walks s b))}
    {entry : J → Budget.Entry x.size (walks s b) (steps U) → C}
    (B : Bins d m) (t : Seed U hU) (F : Scale x m a b s)

def portSum (G : System S J) (i : S) (p : System.Port) (f : J → ℝ) :=
  ∑ j, if G.port j p = some i then f j else 0

def Conserved (G : System S J) (i : S) (f : J → ℝ) :=
  portSum G i .source f = portSum G i .left f + portSum G i .right f

omit [Fintype S] [DecidableEq J] in
theorem combine {D : Type} [Fintype D] (f : D → J → ℝ) (g : D → ℝ)
    (hf : ∀ u, Conserved G i (f u)) :
    Conserved G i (fun j => ∑ u, f u j * g u) := by
  have he (p) : portSum G i p (fun j => ∑ u, f u j * g u) =
      ∑ u, portSum G i p (f u) * g u := by
    unfold portSum
    simp_rw [sum_mul,ite_mul,zero_mul,ite_sum_zero]
    rw [sum_comm]
  unfold Conserved
  rw [he,he,he,← sum_add_distrib]
  exact sum_congr rfl fun u _ => by rw [hf u,add_mul]


variable (E : Equations G W (Budget.limited (picks s b) (Nat.clog 2 U) all entry zero) ρ)

include E in
omit [DecidableEq J] in
theorem mass_balance (hi : ρ i = 0)
    (r : Budget.Entry x.size (walks s b) (steps U)) (hr : r ∈ available x s b U)
    (hs : ∀ u : Budget.Name x.size (walks s b) × Slot (steps U),
      u.1 ∉ all i → r u = none) :
    Conserved G i (fun j => W.mass (entry j r)) := by
  have hb := E.balance i r hr (by
    intro u hu
    exact hs u (fun h => hu (mem_product.mpr ⟨h,mem_univ _⟩)))
  simpa only [Conserved,portSum,atPort,Budget.limited,hi,ite_self,zero_add,sum_add_distrib] using hb

include E in
omit [DecidableEq J] in
theorem read_balance (hi : ρ i = 0)
    (K : Finset (Fin x.size)) (hk : K.card ≤ s)
    (sub : x.kept K ×ˢ (univ : Finset (Fin (walks s b))) ⊆ all i)
    (z : Replies x.size (walks s b) U) :
    Conserved G i (fun j => W.mass (Padding.pack 0 (entry j) zero
      (record (probes B t F K hk) univ z))) := by
  let c := retain B t F K hk
  let r := record (probes B t F K hk) univ z
  have hr := c.cover_sparse (thin B t F K hk) (Nat.clog 2 U) univ z
  by_cases hv : Padding.valid 0 r
  · simp only [Padding.pack,show Padding.valid 0 (record (probes B t F K hk) univ z) from hv,if_true]
    apply mass_balance E hi _ (Padding.mem_family.mp hr)
    intro u hu
    have hn : u.1.1 ∉ x.kept K := fun h => hu (sub (mem_product.mpr ⟨h,mem_univ _⟩))
    have ha : u.1 ∉ Budget.active (walks s b) (c.lengths z) := by
      simp [Budget.active,c,retain,selected,hn]
    simp only [Padding.strip,record,mem_univ,if_true,Budget.Cut.ask,if_neg ha]
  change Conserved G i (fun j => W.mass (Padding.pack 0 (entry j) zero r))
  simp [Padding.pack,hv,Conserved,portSum,show W.mass zero = 0 from E.zero]

variable [Fintype I] (D : Slots x q)

def momentAt (j : J) :=
  D.tests.joint (sparseLaw B t F (show W.mass zero = 0 from E.zero)
    (show Allows W (entry j) (available x s b U) from E.legal j))

omit [DecidableEq J] in
theorem moment_balance (hi : ρ i = 0) (hcap : Fintype.card I ≤ s)
    (u : Cut q) (sub : x.kept (D.tests.keys u) ×ˢ (univ : Finset (Fin (walks s b))) ⊆ all i) :
    Conserved G i (fun j => momentAt B t F E D j u) := by
  let K := D.tests.keys u
  have hk : K.card ≤ s := (D.tests.keys_card u).trans hcap
  have hh := combine (G := G) (i := i)
    (fun z j => W.mass (Padding.pack 0 (entry j) zero (record (probes B t F K hk) univ z)))
    (fun z => ∏ l, D.tests.value l (u l) (guesses x B t z))
    (read_balance B t F E hi K hk sub)
  refine Eq.mpr (congrArg (Conserved G i) ?_) hh
  funext j
  unfold momentAt TestSystem.joint
  simp only [sparseLaw]
  rw [dif_pos (show (D.tests.keys u).card ≤ s from hk)]
  rfl

omit [DecidableEq J] in
/-- The state equation holds for each complete vector of proxy labels.
The condition on support is separate for each cut vector. Their union
over all cut vectors can be larger than the sparse request budget. -/
theorem label_balance (hi : ρ i = 0) (hcap : 2 * Fintype.card I ≤ s)
    (sub : ∀ u, x.kept (D.tests.keys u) ×ˢ (univ : Finset (Fin (walks s b))) ⊆ all i)
    (y : Label q) :
    Conserved G i (fun j => atom (momentAt B t F E D j) y) := by
  exact combine (fun u j => momentAt B t F E D j u)
    (fun u => ∏ l, Labels.coeff (y l) (u l))
    (fun u => moment_balance B t F E D hi (by omega) u (sub u))

end
end IntervalSums.Comparison.Pivot
