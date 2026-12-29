/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPTime
public import IntervalSums.MachineJointLPWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # From the original tape to the expanded scalar LP instance -/

namespace IntervalSums.Machine.JointLP
open Words VectorLP Mixed CutPaths
noncomputable section

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536

variable {ι : Type} {n : ι → ℕ}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)] [∀ i, DecidableEq (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Exponent)
    (T : (i : ι) → Tables (C i) (I i)) (ω : (i : ι) → I i → ℚ) (δ : ι → ℚ)

def query (i : ι) := (a i).request (p i).canonical (bits (p i).canonical (r i)) (T i) (ω i) (δ i)

def network (i : ι) := program (p i).canonical (bits (p i).canonical (r i)) (T i) (ω i) (δ i)

theorem prepare (he : Signed.evaluator p)
    (ho : ∀ i, (network p r T ω δ i).encode = result (p i).canonical (μ i) (r i)) :
    PT (resource p a μ r) (source p a μ r) (fun i => (network p r T ω δ i).encode) ∧
      PT (resource p a μ r) (source p a μ r) (fun i => (query p a r T ω δ i).input) ∧
      Bound (resource p a μ r) (GramLP.resource (query p a r T ω δ)) := by
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let B := fun i => bits (p i).canonical (r i)
  have hv : Bound (resource p a μ r) (fun i => VectorBudget.budget (source p a μ r i)
      (u i) (m i) (d i) (B i)) := (Bound.base _).mono (fun _ => Nat.le_add_right _ _)
  have hs : Bound (resource p a μ r) (fun i => GramLP.budget (source p a μ r i)
      (n i+1) (a i).power (a i).η) := (Bound.base _).mono (fun _ => Nat.le_add_left _ _)
  have h := PT.id (hv.trans (VectorBudget.budgetShort (source p a μ r) u m d B))
  have ht := hv.trans (VectorBudget.budgetCount (source p a μ r) u m d B)
  unfold source Extra.source VectorLP.input at h
  have hd := raw_pt (p := p) h.left.right.right
  have hr := result_pt (p := fun i => (p i).canonical) (r := r)
    he hd h.left.right.left h.left.left ht
  have hw := bits_pt (r := r) hd h.left.left
  have hy : PT (resource p a μ r) (source p a μ r) (fun i => (network p r T ω δ i).encode) :=
    hr.eq fun i => (ho i).symm
  have hx := requestPT (fun i => (p i).canonical) a T ω δ hd hw ht h.right hy
  exact ⟨hy,hx,(hx.output.inc 2).mul (hs.trans (GramLP.bExpansion _ _ _ _))⟩

end
end IntervalSums.Machine.JointLP
