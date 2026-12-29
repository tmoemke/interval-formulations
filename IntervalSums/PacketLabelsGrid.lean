/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relating stored proxy marks across bands

Every coarser grid tests a subset of the full grid of one source.
For a fixed ordered proxy vector the selected label is the integer
quotient of the finer label. No independence of marks is needed.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Labels Labels.Multi Anchor.Subdivision Anchor.Subdivision.Witness
  Comparison Comparison.Pivot Comparison.Pivot.Band Finset
noncomputable section

variable {a q l m P : ℕ}

theorem point_matches (G : Grid a q l) (x : Fin (perfect a).size → ℝ)
    (hx : ∀ i j, (perfect a).leftOf i j → x i ≤ x j) (c : ℝ) :
    let T := G.tests (fun _ : Unit => c)
    T.Matches x (T.labelOf x) := by
  intro T
  apply T.matches_of_antitone
  intro i
  apply Fin.antitone_iff_succ_le.mpr
  intro j
  exact T.next (K := univ) i j x (fun p _ => mem_univ p) (fun p _ => mem_univ p)
    (fun p _ r _ h => hx p r h)

theorem pivot_same (G : Grid a q l) (F : Grid a q 0)
    (j : ℕ) (hj : 0 < j) (hu : j < q / 2^l)
    (hj' : 0 < j * 2^l) (hu' : j * 2^l < q / 2^0) :
    G.pivot j hj hu = F.pivot (j * 2^l) hj' hu' := by
  apply (rankEquiv (perfect a)).injective
  apply Fin.ext
  rw [rankEquiv_apply,rankEquiv_apply]
  apply Nat.add_right_cancel (m := 1)
  rw [G.rank,F.rank,Grid.stride,Grid.stride,pow_zero,one_mul,mul_assoc]

theorem point_coarsen (G : Grid a q l) (F : Grid a q 0) (x : Fin (perfect a).size → ℝ)
    (hx : ∀ i j, (perfect a).leftOf i j → x i ≤ x j) (c : ℝ) :
    (point G x c).val = (point F x c).val / 2^l := by
  have hh (j : ℕ) (hj : 0 < j) (hu : j < q / 2^l) :
      j ≤ (point G x c).val ↔ j ≤ (point F x c).val / 2^l := by
    have hj' := Nat.mul_pos hj (Nat.two_pow_pos l)
    have hu' : j * 2^l < q / 2^0 := by
      rw [pow_zero,Nat.div_one]
      exact (Nat.mul_lt_mul_of_pos_right hu (Nat.two_pow_pos l)).trans_eq (Nat.div_mul_cancel G.step)
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
    refine ((point_matches G x hx c).interior () hj hu).trans ?_
    refine Iff.trans ?_ ((point_matches F x hx c).interior () hj' hu').symm
    change x (G.pivot j hj hu) ≤ c ↔ x (F.pivot _ hj' hu') ≤ c
    rw [pivot_same G F j hj hu hj' hu']
  have hb : (point F x c).val / 2^l < q / 2^l := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l)).mpr
    rw [Nat.div_mul_cancel G.step]
    simpa using (point F x c).isLt
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos (point G x c).val with h|h
    · exact h.le.trans (Nat.zero_le _)
    · exact (hh _ h (point G x c).isLt).mp le_rfl
  · rcases Nat.eq_zero_or_pos ((point F x c).val / 2^l) with h|h
    · exact h.le.trans (Nat.zero_le _)
    · exact (hh _ h hb).mpr le_rfl

theorem Origin.vector_ordered {Ω : Type} {k : Fin (Full.cap m)}
    (A : Origin P Ω k) (p : Policy) (ω : Ω)
    (i j : Fin (perfect (m-k.val/2)).size)
    (hij : (perfect (m-k.val/2)).leftOf i j) :
    A.vector p ω i ≤ A.vector p ω j := by
  letI := p.fin
  let a := m-k.val/2
  let g := profile a (D P k.val) A.H.d A.H.f A.H.c
  let adm := admitPaths a (D P k.val) A.H.d A.H.f A.H.c
  let W := A.W ω
  let hz := A.hz ω
  have h := g.sorted (g.charges p.α p.u) (fun _ => p.u) (g.name adm)
    (g.visible adm (2^a)) univ (full_cap a) (W.full hz)
  exact h.proxy_mono A.seed (full_scale a) (full_cap a)
    (W.reply hz p.α p.u A.seed) i (by simp [kept_univ]) j (by simp [kept_univ]) hij

/-- The measured source marks in a single score record are the high
bits of the full proxy labels, regardless of the two source resolutions. -/
theorem point_full (G : Grid a q l) (x : Fin (perfect a).size → ℝ)
    (hx : ∀ i j, (perfect a).leftOf i j → x i ≤ x j) (c : ℝ) :
    (point G x c).val =
      (point (Grid.dyadic (Nat.zero_le a) le_rfl) x c).val / (2^a / q) / 2^l := by
  let F : Grid a q 0 := ⟨G.common,by simp⟩
  let A := Grid.dyadic (Nat.zero_le a) (le_refl a)
  rw [point_coarsen G F x hx]
  apply congrArg (· / 2^l)
  let s := 2^a / q
  have he : q * s = 2^a := Nat.mul_div_cancel' G.common
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by
    rw [h,mul_zero] at he
    exact (Nat.two_pow_pos a).ne he
  have hh (j : ℕ) (hj : 0 < j) (hu : j < q / 2^0) :
      j ≤ (point F x c).val ↔ j ≤ (point A x c).val / s := by
    have hj' := Nat.mul_pos hj hs
    have hu' : j * s < 2^a / 2^0 := by
      simp only [pow_zero,Nat.div_one] at hu ⊢
      exact (Nat.mul_lt_mul_of_pos_right hu hs).trans_eq he
    rw [Nat.le_div_iff_mul_le hs]
    refine ((point_matches F x hx c).interior () hj hu).trans ?_
    refine Iff.trans ?_ ((point_matches A x hx c).interior () hj' hu').symm
    change x (F.pivot j hj hu) ≤ c ↔ x (A.pivot _ hj' hu') ≤ c
    have hp : F.pivot j hj hu = A.pivot _ hj' hu' := by
      apply (rankEquiv (perfect a)).injective
      apply Fin.ext
      rw [rankEquiv_apply,rankEquiv_apply]
      apply Nat.add_right_cancel (m := 1)
      rw [F.rank,A.rank,Grid.stride,Grid.stride,pow_zero,one_mul,one_mul,
        Nat.div_self (Nat.two_pow_pos a),mul_one]
    rw [hp]
  have hb : (point A x c).val / s < q / 2^0 := by
    conv_rhs => rw [pow_zero,Nat.div_one]
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    rw [he]
    simpa using (point A x c).isLt
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos (point F x c).val with h|h
    · exact h.le.trans (Nat.zero_le _)
    · exact (hh _ h (point F x c).isLt).mp le_rfl
  · rcases Nat.eq_zero_or_pos ((point A x c).val / s) with h|h
    · exact h.le.trans (Nat.zero_le _)
    · exact (hh _ h hb).mpr le_rfl

namespace Target
variable {b n d H : ℕ} {S A I Z : Type}
    (P : Instance n A S I Z) (L : Levels I H) (p : PatternRoles.Pattern)

/-- A telescoping identity using the actual grid tests, before
the objective signs are reinserted. -/
theorem pair_telescope (ha : d ≤ a) (hb : d ≤ b)
    (x : Fin (perfect a).size → ℝ) (y : Fin (perfect b).size → ℝ)
    (hx : ∀ i j, (perfect a).leftOf i j → x i ≤ x j)
    (hy : ∀ i j, (perfect b).leftOf i j → y i ≤ y j)
    (cut cut' : Option Z → ℝ) (z : Z) (v : ℕ) :
    let u := point (Grid.dyadic (Nat.zero_le d) ha) x (cut (some z))
    let u' := point (Grid.dyadic (Nat.zero_le d) hb) y (cut' (some z))
    let record := fun j : Fin d =>
      Draw.pairCode (Grid.dyadic j.isLt.le ha) (Grid.dyadic j.isLt.le hb)
        x y cut cut' (some z)
    (∑ j : Fin d, difference P L p (2^d) j.val z v (record j).2.1.val (record j).2.2.val) =
      payoff P L p (2^d) z v u.val u'.val - payoff P L p (2^d) z v 0 0 := by
  intro u u' record
  have hu : u.val < 2^d := by simpa using u.isLt
  have hu' : u'.val < 2^d := by simpa using u'.isLt
  refine Eq.trans ?_ (sum_difference P L p z v hu hu')
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  unfold record Draw.pairCode
  simp only [point_coarsen (Grid.dyadic j.isLt.le ha) (Grid.dyadic (Nat.zero_le d) ha) x hx,
    point_coarsen (Grid.dyadic j.isLt.le hb) (Grid.dyadic (Nat.zero_le d) hb) y hy]
  rfl

end Target
end
end IntervalSums.Upper.NamedKey.GridFit
