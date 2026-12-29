/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceCycle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite integral decomposition by two-sided perturbation

At a nonintegral circulation we move in either direction until one more
coordinate is fixed. The two stopping distances determine the weights.
-/

namespace IntervalSums.Service.Circulation
open Finset Flow
noncomputable section

variable {E V : Type} [Fintype E]
variable {a b : E → V} {c : E → ℕ} {x d : E → ℝ}

private def room (c : E → ℕ) (x d : E → ℝ) (i : E) : ℝ :=
  if 0 < d i then ((c i : ℝ) - x i) / d i else x i / (-d i)

private theorem room_pos {i : E} (hi : i ∈ interior c x) (h : d i ≠ 0) :
    0 < room c x d i := by
  obtain ⟨hl,hu⟩ := mem_interior.mp hi
  unfold room
  split
  · exact div_pos (sub_pos.mpr hu) (by assumption)
  · exact div_pos hl (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) h))

private theorem room_le {i : E} (hi : i ∈ interior c x) (h : d i ≠ 0)
    {t : ℝ} (ht : 0 < t) (hmax : t ≤ room c x d i) :
    0 ≤ x i + t * d i ∧ x i + t * d i ≤ c i := by
  obtain ⟨hl,hu⟩ := mem_interior.mp hi
  unfold room at hmax
  split at hmax
  · rename_i hpos
    exact ⟨add_nonneg hl.le (mul_pos ht hpos).le,
      by linarith [(le_div_iff₀ hpos).mp hmax]⟩
  · rename_i hn
    have hneg : d i < 0 := lt_of_le_of_ne (le_of_not_gt hn) h
    have hm := (le_div_iff₀ (neg_pos.mpr hneg)).mp hmax
    constructor
    · linarith
    · linarith [mul_neg_of_pos_of_neg ht hneg]

omit [Fintype E] in
private theorem room_end {i : E} (h : d i ≠ 0) :
    x i + room c x d i * d i = 0 ∨ x i + room c x d i * d i = c i := by
  unfold room
  split
  · right
    rw [div_mul_cancel₀ _ h]
    ring
  · left
    rw [div_neg,neg_mul,div_mul_cancel₀ _ h]
    ring

private theorem next (hb : Balanced a b x) (hx : Bounded c x)
    (hd : Balanced a b d) (hs : ∀ i, i ∉ interior c x → d i = 0)
    (hn : ∃ e, d e ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∃ x' : E → ℝ, Balanced a b x' ∧ Bounded c x' ∧
      (interior c x').card < (interior c x).card ∧
      (∀ i, x' i = x i + t * d i) := by
  classical
  let s := univ.filter (fun i => d i ≠ 0)
  have he (i : E) : i ∈ s ↔ d i ≠ 0 := by simp [s]
  have hi {i : E} (h : d i ≠ 0) : i ∈ interior c x :=
    by_contra fun h' => h (hs i h')
  have hh : s.Nonempty := by
    obtain ⟨e,he'⟩ := hn
    exact ⟨e,(he e).mpr he'⟩
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (room c x d) hh
  have hj' := (he j).mp hj
  let t := room c x d j
  have ht : 0 < t := room_pos (hi hj') hj'
  refine ⟨t,ht,fun i => x i + t * d i,?_,?_,?_,fun i => rfl⟩
  · intro g
    simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum,hb g,hd g,mul_zero,add_zero]
  · intro i
    by_cases h : d i = 0
    · simpa only [h, mul_zero,add_zero] using hx i
    exact room_le (hi h) h ht (hmin i ((he i).mpr h))
  · apply card_lt_card
    constructor
    · intro i h
      by_contra hm
      simp only [hs i hm,mul_zero,add_zero,mem_interior] at h
      exact hm (mem_interior.mpr h)
    · intro h
      have hh' := mem_interior.mp (h (hi hj'))
      rcases room_end (x := x) (c := c) hj' with eq|eq
      · exact hh'.1.ne eq.symm
      · exact hh'.2.ne eq

/-- All outcomes are integral, with the original capacities and arc means. -/
theorem integral (hb : Balanced a b x) (hx : Bounded c x) :
    ∃ L : Law (E → ℝ), L.Normal ∧
      L.Supports (fun y => Balanced a b y ∧ Bounded c y ∧ ∀ i, ∃ k : ℤ, y i = k) ∧
      ∀ i, L.avg (fun y => y i) = x i := by
  classical
  induction n : (interior c x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hg : ∀ i, ∃ k : ℤ, x i = k
    · exact ⟨Law.pure x, by simp [Law.Normal], fun _ _ => ⟨hb,hx,hg⟩, fun i => by simp⟩
    push Not at hg
    obtain ⟨e,he⟩ := hg
    obtain ⟨d,hd,hs,hde⟩ := direction hx hb (e := e) (by simpa using he)
    have hdn : Balanced a b (fun i => -d i) := by
      intro g
      simp [neg_mul,sum_neg_distrib,hd g]
    obtain ⟨t,ht,y,hby,hcy,hly,ey⟩ := next hb hx hd hs ⟨e,by simp [hde]⟩
    obtain ⟨u,hu,z,hbz,hcz,hlz,ez⟩ := next hb hx hdn
      (fun i hi => by simp [hs i hi]) ⟨e,by simp [hde]⟩
    obtain ⟨Y,hY,sY,eY⟩ := ih _ (hly.trans_eq n) hby hcy rfl
    obtain ⟨Z,hZ,sZ,eZ⟩ := ih _ (hlz.trans_eq n) hbz hcz rfl
    let w : Bool → ℝ := fun b => if b then u / (u+t) else t / (u+t)
    have hpos : 0 < u + t := add_pos hu ht
    have hw : ∀ i, 0 ≤ w i := by
      intro i
      unfold w
      split <;> positivity
    have hsum : ∑ i, w i = 1 := by
      simp only [Fintype.sum_bool,w,if_true,Bool.false_eq_true,if_false]
      rw [← add_div,div_self hpos.ne']
    let K : Bool → Law (E → ℝ) := fun b => if b then Y else Z
    refine ⟨Law.mix w hw K, Law.mix_normal w hw K hsum ?_, Law.mix_support w hw K ?_, ?_⟩
    · intro j _
      cases j
      · exact hZ
      · exact hY
    · intro j _
      cases j
      · exact sZ
      · exact sY
    · intro i
      rw [Law.mix_avg,Fintype.sum_bool]
      change u / (u+t) * Y.avg (fun y => y i) +
        t / (u+t) * Z.avg (fun z => z i) = _
      rw [eY,eZ,ey,ez]
      field_simp
      ring

end
end IntervalSums.Service.Circulation
