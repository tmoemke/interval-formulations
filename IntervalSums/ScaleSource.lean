/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Nonnegative scaling of source tables

Keep all requests and answers fixed while multiplying their masses by
the same factor. Every positive scaled mass already had positive mass,
so the support constraints also hold when the factor is zero.
-/
namespace IntervalSums
open Finset
noncomputable section

namespace Flow.Table
variable {C : Type} (W : Table C) {p : ℝ} (hp : 0 ≤ p)

def scale : Table C where
  mass c := p * W.mass c
  nonneg c := mul_nonneg hp (W.nonneg c)
  legal := W.legal
  marginal c _ _ next h := by rw [← mul_sum,W.marginal c next h]

@[simp] theorem scale_mass (c : C) : (W.scale hp).mass c = p * W.mass c := rfl

end Flow.Table

namespace Comparison.Pivot.Band
open Batch Anchor.Search Requests Adaptive Flow.Transcript

variable {m d U a b s : ℕ} {hU : 0 < U} {C Z : Type} {x : Requests}

namespace SourceRaw
variable {t : Seed U hU} {cell : Fin x.size → Z} (L : SourceRaw C x s b d t cell)
    {p : ℝ} (hp : 0 ≤ p)

def scale : SourceRaw C x s b d t cell where
  W := L.W.scale hp
  zero := L.zero
  hz := by simp [L.hz]
  single := L.single
  pair := L.pair
  legal := L.legal
  law i j hij hc := by
    have h := L.law i j hij hc
    constructor
    · intro y r hr
      simp only [Flow.Table.scale_mass,← mul_sum,h.row y r hr]
    · intro y r hr
      simp only [Flow.Table.scale_mass,← mul_sum,h.col y r hr]
  order i j hij hc y v r hr h :=
    L.order i j hij hc y v r hr (pos_of_mul_pos_right h hp)
  agrees i y r hr h := L.agrees i y r hr (pos_of_mul_pos_right h hp)

@[simp] theorem scale_single (i : Fin x.size) (y : Number d)
    (r : Budget.Entry x.size (walks s b) (steps U)) :
    (L.scale hp).W.mass ((L.scale hp).single i y r) = p * L.W.mass (L.single i y r) := rfl

@[simp] theorem scale_mass (q : Fin x.size → Rule d) (F : Scale x m a b s)
    {K : Finset (Fin x.size)} (hk : K.card ≤ s) (z : Replies x.size (walks s b) U)
    (i : Fin x.size) (y : Number d) :
    (L.scale hp).mass q F hk z i y = p * L.mass q F hk z i y := rfl

end SourceRaw

namespace Cells
variable {I : Type} [Nonempty Z] [Fintype I] (G : Cells Z m d) (A : Admission x Z)
    (u : G.Descriptor A univ) (α r : I → ℝ)
    (F : Scale x m a b s) (hk : (univ : Finset (Fin x.size)).card ≤ s)
    (M : ∀ t : Seed U hU, SourceRaw C x s b d t (G.name A univ u))

theorem scale_loss {w : Seed U hU → ℝ} (h : ∀ t, 0 ≤ w t)
    (t : Seed U hU) (z : Replies x.size (walks s b) U) (i : Fin x.size) :
    G.loss A u α r F hk (fun t => (M t).scale (h t)) t z i =
      w t * G.loss A u α r F hk M t z i := by
  simp only [loss,SourceRaw.scale_mass,mul_assoc,mul_sum]

end Cells
end Comparison.Pivot.Band
end
end IntervalSums
