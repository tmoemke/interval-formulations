/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRiskHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Weighted comparison loss with varying headers and endpoint cells

Only the finitely many observed pairs of header and policy parameter
enter the partition. No finite alphabet or decidable equality assumption
on the underlying endpoint data is required.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band Flow
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m M : ℕ} {k : Fin (Full.cap m)} {J B : Type} [Fintype J]

variable (k) (A : J → Origin M Unit k) (p : B → Policy) (x : J → B)
    (μ : J → ℝ) (s : J → PhysicalSeeds m M)
    (mark : J → Fin (perfect (m-k.val/2)).size → ℕ) (coord : B → ℕ → ℝ)

set_option maxHeartbeats 600000 in
theorem grouped_charge (hp : ∀ j, 0 ≤ μ j)
    (hd : ∀ j, (A j).H.d + 10 ≤ U M k.val)
    (hs : ∀ j, (A j).seed = s j k)
    (hz : ∀ j (i : Fin (perfect (m-k.val/2)).size), (A j).z () ((perfect (m-k.val/2)).orderAt 0 i) = coord (x j) (mark j i))
    (hm : ∀ i (F : B → ℕ → MarkName M k → PhysicalSeeds m M → ℝ),
      (∑ j, μ j * F (x j) (mark j i) (actualName (A j) i) (s j)) =
        ∑ j, μ j * (Law.uniform _).avg (F (x j) (mark j i) (actualName (A j) i))) :
    (∑ j, μ j * ∑ i, mismatch (p (x j)).α (p (x j)).u
      (((A j).W ()).positions i) ((A j).vector (p (x j)) () i)) ≤
      2 * ∑ j, μ j * Grid.total (p (x j)).α := by
  let tag (j : J) := (x j,(A j).H)
  have he (f : J → ℝ) : (∑ j, f j) =
      ∑ y ∈ univ.image tag, ∑ j with tag j = y, f j :=
    (sum_fiberwise_of_maps_to (g := tag) (fun j hj => mem_image_of_mem tag hj) f).symm
  change (∑ j, μ j * risk (A j) (p (x j))) ≤ _
  rw [he (fun j => μ j * risk (A j) (p (x j))),
    he (fun j => μ j * Grid.total (p (x j)).α),mul_sum]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨r,_,rfl⟩ := mem_image.mp hy
  let ν (j : J) := if tag j = tag r then μ j else 0
  have hn (j) : 0 ≤ ν j := by unfold ν; split <;> [exact hp _; exact le_rfl]
  have htag (j) (hj : ν j ≠ 0) : tag j = tag r :=
    Classical.byContradiction fun h => hj (if_neg h)
  have hsum (f : J → B → ℝ) :
      (∑ j with tag j = tag r, μ j * f j (x j)) = ∑ j, ν j * f j (x r) := by
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : tag j = tag r
    · rw [if_pos h,show ν j = μ j from if_pos h,show x j = x r from congrArg Prod.fst h]
    rw [if_neg h,show ν j = 0 from if_neg h,zero_mul]
  rw [hsum (fun j b => risk (A j) (p b)),hsum (fun _ b => Grid.total (p b).α),
    ← sum_mul,← mul_assoc]
  refine header_charge k A (p (x r)) ν s hn r (hd r)
    (fun j hj => congrArg Prod.snd (htag j hj)) (fun j _ => hs j) ?_
  intro i G
  let F (b : B) (l : ℕ) (N : MarkName M k) (u : PhysicalSeeds m M) : ℝ :=
    if (b,N.1) = tag r then G (coord b l) N u else 0
  have h (j : J) (u : PhysicalSeeds m M) :
      ν j * G ((A j).z () ((perfect (m-k.val/2)).orderAt 0 i)) (actualName (A j) i) u =
        μ j * F (x j) (mark j i) (actualName (A j) i) u := by
    rw [hz]
    unfold F ν
    change (if tag j = tag r then μ j else 0) * _ = μ j * if tag j = tag r then _ else 0
    split <;> simp
  refine Eq.trans (sum_congr rfl fun j _ => h j (s j)) ((hm i F).trans ?_)
  refine sum_congr rfl fun j _ => ?_
  rw [← Law.avg_scale,← Law.avg_scale]
  exact (Law.uniform _).avg_congr fun _ _ => (h j _).symm

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
