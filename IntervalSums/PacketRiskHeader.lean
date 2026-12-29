/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRisk
public import IntervalSums.PacketMarkName
public import IntervalSums.SourcePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Single-mark tests on a fixed physical header

The seed used by the search is just one component of the physical
seed. A test of the retained leaf and its local number can be evaluated
from the name, one coordinate and that component.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band Flow
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m M : ℕ} {k : Fin (Full.cap m)} {J B : Type} [Fintype J]

def actualName (A : Origin M Unit k) (i : Fin (perfect (m-k.val/2)).size) : MarkName M k :=
  ⟨A.H,(A.W ()).leaf (A.hz ()) i⟩

def risk (A : Origin M Unit k) (p : Policy) : ℝ :=
  ∑ i, mismatch p.α p.u ((A.W ()).positions i) (A.vector p () i)

variable (k) (A : J → Origin M Unit k) (p : Policy) (μ : J → ℝ) (s : J → PhysicalSeeds m M)

local notation "depth" => m-k.val/2

set_option maxHeartbeats 600000 in
theorem header_charge (hp : ∀ j, 0 ≤ μ j) (r : J)
    (hd : (A r).H.d + 10 ≤ U M k.val)
    (hh : ∀ j, μ j ≠ 0 → (A j).H = (A r).H)
    (hs : ∀ j, μ j ≠ 0 → (A j).seed = s j k)
    (hm : ∀ (i : Fin (perfect depth).size) (G : ℝ → MarkName M k → PhysicalSeeds m M → ℝ),
      (∑ j, μ j * G ((A j).z () ((perfect depth).orderAt 0 i)) (actualName (A j) i) (s j)) =
        ∑ j, μ j * (Law.uniform _).avg
          (G ((A j).z () ((perfect depth).orderAt 0 i)) (actualName (A j) i))) :
    (∑ j, μ j * risk (A j) p) ≤ 2 * (∑ j, μ j) * Grid.total p.α := by
  let H := (A r).H
  let C (j : J) : AtHeader M k H :=
    if h : μ j ≠ 0 then (hh j h ▸ (A j).chunk : AtHeader M k (A r).H) else (A r).chunk
  let X (j : J) := join (fun _ : Unit => C j) (s j k)
  have he (j) (hj : μ j ≠ 0) : X j = A j := by
    unfold X C
    rw [dif_pos hj,← hs j hj]
    exact join_chunk _ (hh j hj)
  have hsum (F : J → Origin M Unit k → ℝ) :
      (∑ j, μ j * F j (A j)) = ∑ j, μ j * F j (X j) := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : μ j = 0
    · simp [hj]
    rw [he j hj]
  rw [hsum (fun _ Y => risk Y p)]
  refine weighted_charge (fun j => (C j).W) (fun j => (C j).hz)
    p.α p.u μ (fun j => s j k) hp hd (marks M k.val) ?_
  intro i F
  let G (z : ℝ) (N : MarkName M k) (u : PhysicalSeeds m M) : ℝ :=
    if h : N.1 = H then
      let l : Name depth (D M k.val) H.f := h ▸ N.2
      F l (l.readRaw H.c H.d z) (u k)
    else 0
  have hg (j : J) (u : PhysicalSeeds m M) :
      G ((X j).z () ((perfect depth).orderAt 0 i)) (actualName (X j) i) u =
        F ((C j).W.leaf (C j).hz i) ((C j).W.value (C j).hz i) (u k) := by
    unfold G
    rw [dif_pos (show (actualName (X j) i).1 = H from rfl)]
    rfl
  have h := hm i G
  rw [hsum (fun j Y => G (Y.z () ((perfect depth).orderAt 0 i)) (actualName Y i) (s j)),
    hsum (fun _ Y => (Law.uniform _).avg
      (G (Y.z () ((perfect depth).orderAt 0 i)) (actualName Y i)))] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun j _ => congrArg (μ j * ·) (hg j (s j)).symm
  refine sum_congr rfl fun j _ => congrArg (μ j * ·) ?_
  rw [← Sample.uniform_pi_marginal
    (fun d : Fin (Full.cap m) => Seed (U M d.val) (pos_U M d.val)) k]
  exact (Law.uniform (PhysicalSeeds m M)).avg_congr fun j' _ => hg j _

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
