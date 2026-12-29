/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetKeys
public import IntervalSums.MachineGramBudgetOracle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounds for the complete batches, including rejected proposals

The local branch uses the order computed from the requested norm.
On the coded branch the width is the physical order, even when the
original request has a finite exponent.
-/

namespace IntervalSums.Machine.GramLP
open Lower Upper Signed.Gram Signed.Gram.Parameters Candidates

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {ι : Type} {n N R : ι → ℕ} {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

noncomputable def resource (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) (i : ι) :=
  budget (p i).input (n i) (p i).power (p i).ε

theorem bRequest (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :
    PT (resource p) (fun i => (p i).input) (fun i => (p i).input) :=
  PT.id (bShort _ _ _ _)

theorem bLength (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :
    Bound (resource p) (fun i => (p i).L) :=
  (bRequest p).input.inc 2

theorem bCompact (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :
    Bound (resource p) (fun i => expansion (n i) (p i).power (p i).ε) :=
  bExpansion _ _ _ _

variable [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Fintype (Z i)]
    (V : (i : ι) → Scale.Reduction (n i) (Scale.scales (p i).P) (p i).ε)
    (hμ : ∀ i j, 0 ≤ (p i).μ j)

theorem bLocal (e : ℕ) (hn : ∀ i, 2 ≤ n i)
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hl : Bound R (fun i => (p i).L))
    (hs : ∀ i, Parameters.useLocal (p i).power (n i) (1/(p i).ε) = true) (w : ι → Bool) :
    Bound R (fun i => localBatch (p i).P (V i) (p i).μ (hμ i) (w i) (Labels (V i))
      (depth 17 (1/(p i).ε)) (order (p i).power (n i) (1/(p i).ε)) e) := by
  obtain ⟨C,hC⟩ := uniform_budget e
  apply bCandidates C (fun i => (p i).he) (fun i => (p i).h1) hu hl
  intro i
  have he := (p i).he
  have h1 := (p i).h1
  have hc := local_case _ _ ((one_le_div he).mpr h1) (hs i)
  rw [Rat.cast_div,Rat.cast_one] at hc
  rw [depth_real he,order_real _ _ he]
  exact (hC (p i).power.real _ _ _ _ _ _ _ (p i).P (V i) _ (hμ i) (hn i) (p i).size_n
    (p i).size_I (p i).size_S (p i).size_A (p i).size_Z
    (by exact_mod_cast he) (by exact_mod_cast h1)).1 hc (w i)

theorem bCoded (e : ℕ) (hn : ∀ i, 2 ≤ n i)
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hl : Bound R (fun i => (p i).L))
    (hs : ∀ i, Parameters.useLocal (p i).power (n i) (1/(p i).ε) = false) :
    Bound R (fun i => codedBatch (p i).P (V i) (p i).μ (hμ i) (Labels (V i))
      (depth 17 (1/(p i).ε)) (order .infty (n i) (1/(p i).ε)) e) := by
  obtain ⟨C,hC⟩ := uniform_budget e
  apply bCandidates C (fun i => (p i).he) (fun i => (p i).h1) hu hl
  intro i
  have he := (p i).he
  have h1 := (p i).h1
  have hc := coded_case _ _ ((one_le_div he).mpr h1) (hs i)
  rw [Rat.cast_div,Rat.cast_one] at hc
  rw [depth_real he,order_real _ _ he]
  exact (hC (p i).power.real _ _ _ _ _ _ _ (p i).P (V i) _ (hμ i) (hn i) (p i).size_n
    (p i).size_I (p i).size_S (p i).size_A (p i).size_Z
    (by exact_mod_cast he) (by exact_mod_cast h1)).2 hc

theorem bJobs {j u : ι → ℕ} (h : Bound R (fun i => batch (j i) (u i))) : Bound R j :=
  h.mono (fun _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem bWidth {j u : ι → ℕ} (h : Bound R (fun i => batch (j i) (u i))) : Bound R u :=
  h.mono (fun _ => (Nat.le_add_right _ _).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

end IntervalSums.Machine.GramLP
