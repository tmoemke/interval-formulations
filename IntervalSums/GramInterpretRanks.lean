/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretAssigned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checked error for the projected word

On an accepted enlarged tree the decoder and the rank check refer to
the same word. A zero rank vector extends the definition outside the
support of the projected law.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

noncomputable section

variable {n k : ℕ} {S A I Z U T : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

variable {G : System U T}

def projectedRanks (q : Projection G (base P V k)) (x : Flow.Tree T) : RankData n V.H :=
  if h : (base P V k).Accepted (x.map q.tuple) then
    legalRanks P V ⟨_,h⟩
  else ⟨fun _ => 0,fun _ _ _ => le_rfl,fun _ => Nat.two_pow_pos _⟩

variable (q : Projection G (base P V k)) (x₀ : Word n A) {x : Flow.Tree T} (hx : G.Accepted x)

include hx

theorem projected_word :
    Program.word q x₀ x = (Decorated.decode (q.accepted hx)).choose := by
  let y := (Decorated.decode (q.accepted hx)).choose
  have he (f) := (Decorated.decode (q.accepted hx)).choose_spec.2.2.2 f
  simp only [Decorated.total_output,add_left_inj] at he
  have h (i : Fin n × A) : letters (Program.word q x₀ x) i = letters y i := by
    rw [Program.word,dif_pos hx,← (Program.has_word q x hx).choose_spec i]
    exact (x.map_total q.tuple _).symm.trans (Decorated.indicators he i)
  funext i
  have hh := h (i,y i)
  by_contra hn
  change Program.word q x₀ x i ≠ y i at hn
  simp [letters,hn] at hh

theorem projected_checked [Fintype Z] (hε : 0 < ε) (hε' : ε ≤ 1) (w : Z → ℝ) :
    |(∑ z, w z * P.value (Program.word q x₀ x) z) -
      ∑ z, w z * (projectedRanks q x).checked P (Scale.levels P V) z| ≤
      3 * ε / 8 * IntervalSums.mass w := by
  rw [projected_word q x₀ hx,projectedRanks,dif_pos (q.accepted hx),
    ← sum_sub_distrib,IntervalSums.mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_comm (3 * ε / 8)]
  exact mul_le_mul_of_nonneg_left (Scale.checked_error P V _ hε hε'
    (Decorated.decode (q.accepted hx)).choose_spec.2.1 z) (abs_nonneg _)

end
end IntervalSums.TurnRead.Physical.Build
