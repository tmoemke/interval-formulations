/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single endpoint seed for the entire collection

The nonnegative weights may be the site masses of a signed
representation. Geometry and bin-count assumptions are needed
only at sites of positive mass. Every site uses the same seed.
-/
namespace IntervalSums.Upper.Uniform
open Classical Finset Flow Comparison
noncomputable section

variable {B J : Type} [Fintype B] [Fintype J] {d U R : ℕ}

theorem one_seed (hU : 0 < U) (hd : d+10 ≤ U) (hr : 0 < R) (hu : R ≤ U)
    (g : B → Incidences J) (l u : B → Number d)
    (σ : B → ℝ) (hn : ∀ b, 0 ≤ σ b)
    (h : ∀ b, 0 < σ b → (g b).count = R ∧
      (g b).lo ≤ (l b).val ∧ (u b).val ≤ (g b).hi ∧ (l b).val ≤ (u b).val) :
    ∃ s : Seed U hU, ∑ b, σ b * (g b).endpointLoss (l b) (u b) s ≤
      4 / R * ∑ b, σ b * (g b).mass := by
  let L := Law.uniform (Seed U hU)
  let loss (b : B) (s : Seed U hU) := σ b * (g b).endpointLoss (l b) (u b) s
  obtain ⟨s,_,hs⟩ := exists_min_image univ (fun s => ∑ b, loss b s) univ_nonempty
  have he : L.avg (fun _ => ∑ b, loss b s) ≤ L.avg (fun t => ∑ b, loss b t) :=
    L.avg_mono fun i _ => hs _ (mem_univ _)
  rw [L.avg_const (Law.uniform_normal _),L.avg_sum loss] at he
  refine ⟨s,he.trans ?_⟩
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  unfold loss
  rw [L.avg_scale]
  rcases (hn b).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul,mul_zero]
  obtain ⟨hc,hl,hh,hle⟩ := h b hp
  have hb := (g b).loss_bound hU hd (hr.trans_le hc.ge)
    (hc.le.trans hu) (l b) (u b) hl hh hle
  rw [hc] at hb
  exact (mul_le_mul_of_nonneg_left hb hp.le).trans_eq (by ring)
end
end IntervalSums.Upper.Uniform
