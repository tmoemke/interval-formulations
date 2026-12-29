/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Distributing policy loss over addresses

Policy labels are query incidences, so the two arguments remain separate
even when their anchors coincide. Expanding each label's weight partitions
its contribution over all addresses of the corresponding query.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Finset Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Comparison
noncomputable section

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {I Z S A : Type} [Fintype I]

namespace PairSample

variable (D : Heights n I H) (h : ℕ) (d : Fin (Full.cap m)) (dir : Option Bool)
  (α : I → ℝ) (x : PairSample m M)

def argumentLoss (j : I × Bool) :=
  if D.eligibleAt h (D.T h) dir (some (Cuts.blockCells D.weighted h x.src x.dst (D.T h) d M)) j then
    x.disagreements D h d dir α (D.anchor j)
  else 0

theorem argumentLoss_nonneg (j : I × Bool) :
    0 ≤ x.argumentLoss D h d dir α j := by
  unfold argumentLoss
  split
  · exact x.disagreements_nonneg ..
  exact le_rfl

theorem loss_arguments :
    x.loss D h d dir α = ∑ j : I × Bool, |α j.1| * x.argumentLoss D h d dir α j := by
  unfold loss Origin.risk mismatch
  rw [sum_comm]
  change (∑ j : I × Bool, _) = _
  apply sum_congr rfl
  intro j _
  unfold argumentLoss
  have hw : (x.search D h d dir α).α j =
      D.certifiedWeight h α dir (some (Cuts.blockCells D.weighted h x.src x.dst (D.T h) d M)) j := rfl
  have hu : (x.search D h d dir α).u j = D.T h (D.anchor j) := rfl
  simp only [hw,hu,Heights.certifiedWeight]
  split <;> simp [disagreements,mul_sum]
end PairSample

variable [Fintype Z] (P : Instance n A S I Z) (weight : Z → ℝ) (α : I → ℝ)
  (hα : ∀ i, α i = ∑ z with (P.addr z).index = i, |weight z|)

include hα

theorem mass_reindex (f : I → ℝ) :
    (∑ i, |α i| * f i) = ∑ z, |weight z| * f (P.addr z).index := by
  have hn (i : I) : 0 ≤ α i := (hα i).symm ▸ sum_nonneg (fun _ _ => abs_nonneg _)
  simp_rw [abs_of_nonneg (hn _), hα, sum_mul, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by simp

theorem mass_total :
    Grid.total α = ∑ z, |weight z| := by
  simpa [Grid.total] using mass_reindex P weight α hα (fun _ => 1)

theorem PairSample.loss_addresses (D : Heights n I H) (h : ℕ) (d : Fin (Full.cap m))
    (dir : Option Bool) (x : PairSample m M) :
    x.loss D h d dir α =
      ∑ z, |weight z| * ∑ b, x.argumentLoss D h d dir α ((P.addr z).index,b) := by
  rw [loss_arguments,Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  exact mass_reindex P weight α hα (fun i => ∑ b, x.argumentLoss D h d dir α (i,b))

end
end IntervalSums.TurnRead.Physical
