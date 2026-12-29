/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMainFull
public import IntervalSums.MachineGramBudgetRoom
public import IntervalSums.MachinePhysicalRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Resource bounds for compiling a frame -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.Uniform
open Single
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n m M : ι → ℕ} {x : ι → Tape}
    {j : (i : ι) → Source (m i)}
    {p : (i : ι) → LayerPlan (n i) (m i) (M i)}
    {q : (i : ι) → FramePlan (n i) (m i) (M i) 16}

structure FrameBudget (R n m M : ι → ℕ) : Prop where
  grid : Bound R (fun i => 2^(2^m i))
  digits : Bound R (fun i => 2^Packets.digits (n i))
  seed : Bound R (fun i => Nat.card (PhysicalSeeds (m i) (M i)))
  rows : Bound R (fun i => 2^(∑ j : Source (m i), envelopeAt (M i) j))

namespace FrameBudget

theorem ofRoom {N u : ι → ℕ} {Q : ι → ℝ} {sm : Bool}
    (hu : Bound R (fun i => 2^u i))
    (h : ∀ i, Candidates.Room (n i) (m i) (M i) (N i) (Q i) (u i) sm) :
    FrameBudget R n m M :=
  ⟨hu.mono (fun i => Nat.pow_le_pow_right (by decide) (h i).grid),
    hu.mono (fun i => Nat.pow_le_pow_right (by decide) (h i).digits),
    hu.mono (fun i => (h i).seed),
    hu.mono (fun i => Nat.pow_le_pow_right (by decide) (h i).envelope)⟩

theorem pull {κ : Type} (h : FrameBudget R n m M) (l : κ → ι) :
    FrameBudget (R ∘ l) (n ∘ l) (m ∘ l) (M ∘ l) :=
  ⟨h.grid.pull l,h.digits.pull l,h.seed.pull l,h.rows.pull l⟩

theorem depth (h : FrameBudget R n m M) : Bound R (fun i => 2^m i) :=
  h.grid.mono (fun _ => Nat.lt_two_pow_self.le)

theorem one (h : FrameBudget R n m M) (j : (i : ι) → Source (m i)) :
    Physical.Room R (fun i => m i - (j i).1.val/2) (fun i => Upper.D (M i) (j i).1.val)
      (fun i => (LayerPlan.budget (j i)).selected) (fun i => (LayerPlan.budget (j i)).excess)
      (fun i => Upper.U (M i) (j i).1.val) := by
  constructor
  · exact h.grid.mono (fun _ => Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  exact h.rows.mono (fun i => Nat.pow_le_pow_right (by decide)
    (Finset.single_le_sum (f := envelopeAt (M i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j i))))

theorem proposals (h : FrameBudget R n m M) :
    Bound R (fun i => LayerPlan.proposals (m i) (M i)) := by
  apply ((h.grid.pow 1000).mul (h.rows.pow 3)).mono
  intro i
  apply (LayerPlan.proposals_bound _ _).trans_eq
  rw [pow_add,mul_comm 1000,mul_comm 3,pow_mul,pow_mul]

theorem layer (h : FrameBudget R n m M) (p : (i : ι) → LayerPlan (n i) (m i) (M i)) :
    Bound R (fun i => Nat.card (p i).Column) :=
  h.proposals.mono (fun i => (p i).length.symm.trans_le (p i).candidates_le)

theorem frame (h : FrameBudget R n m M) (q : (i : ι) → FramePlan (n i) (m i) (M i) 16) :
    Bound R (fun i => Nat.card (q i).Column) := by
  apply ((h.seed.mul h.proposals).pow 16).mono
  intro i
  apply ((q i).length.symm.trans_le (q i).candidates_le).trans_eq
  rw [FramePlan.proposals,Nat.card_eq_fintype_card]

theorem layerStates (h : FrameBudget R n m M) :
    Bound R (fun i => 2^layerBits (m i)) := by
  apply (h.grid.pow layerConstant).mono
  intro i
  rw [← pow_mul,Nat.mul_comm _ layerConstant]
  exact Nat.pow_le_pow_right (by decide) (layerBits_bound _)

theorem frameStates (h : FrameBudget R n m M) :
    Bound R (fun i => 2^(16*layerBits (m i))) :=
  (h.layerStates.pow 16).mono (by intro i; rw [Nat.mul_comm 16,pow_mul])

theorem seed_pt (h : FrameBudget R n m M) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) :
    PT R x (fun i => table (physical (m i) (M i)).code (physical (m i) (M i)).input.data) :=
  (genPhysical hm hM).build (h.seed.mono (fun _ => (Listing.count_nat _).le))

end FrameBudget
end
end IntervalSums.Machine.GramLP
