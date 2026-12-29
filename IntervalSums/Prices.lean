/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LocalValue
public import IntervalSums.Turns
public import IntervalSums.Optimization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local contribution of a meeting to the penalized objective

The table for one meeting is read by distance, slot, role and mark.
Only the values at admissible indices are used. A level above the root
contributes nothing, even when the nominal distance cap exceeds the height.
-/
namespace IntervalSums.Prices
open Geometry Rounding Finset Classical
noncomputable section

abbrev Report := ℕ → Fin 96 → Fin 3 → ℕ → ℕ

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

def weight (h : ℕ) := atHeight w (RankData.level P L) h
def resolution (m k : ℕ) := cells ((2:ℝ)^m) k

def record (e u : ℕ) : Report := fun k =>
  scan P X (weight P L w (e-k)) (resolution m k) (e-k) k (Full.resolution m k) u

def bill (e l r : ℕ) (f : Report) (d : D) (k : ℕ) (p : Fin 96) :=
  let h := RankData.level P L d
  let t : Tests := fun i ν => test P (weight P L w h) (resolution m k) d l r i (f k p i ν)
  if e = h+k then localValue P L l r h k (Full.resolution m k) p d t else 0

def income (e l r : ℕ) (f : Report) : ℝ :=
  ∑ d, w d * ∑ k ∈ range (Full.cap m), ∑ p, bill P L w m e l r f d k p

def charge (e l r : ℕ) (f : Report) (a : Fin (2^Full.cap m)) : ℝ :=
  income P L w m e l r f - Turns.localFee P L w m e l r a

def value (e u : ℕ) :=
  let M := X.block e u
  charge P L w m e M.lo M.hi (record P L X w m e u) (Turns.memory _ u)

def term (d : D) (k u : ℕ) (p : Fin 96) :=
  let h := RankData.level P L d
  (data X h k (Full.resolution m k) u).eval n (weight P L w h) (cuts P) (resolution m k)
    p d (slot P L X h k u p d) true

theorem term_eq (d : D) (k u : ℕ) (p : Fin 96)
    (hu : u ∈ X.occupied (RankData.level P L d + k)) :
    let e := RankData.level P L d + k
    let M := X.block e u
    bill P L w m e M.lo M.hi (record P L X w m e u) d k p = term P L X w m d k u p := by
  dsimp only [bill,record,term]
  rw [if_pos rfl,Nat.add_sub_cancel]
  exact (localValue_eq P L X _ _ d hu (Nat.two_pow_pos _) rfl p).symm

theorem outside (d : D) (k u : ℕ) (p : Fin 96)
    (hh : H+1 < RankData.level P L d + k) :
    term P L X w m d k u p = 0 := by
  let h := RankData.level P L d
  have hb : h ≤ H := L.height_le _
  change H+1 < h+k at hh
  have hz : ∀ i ∈ X.occupied h, i / 2^(k-1) = 0 := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    rw [← X.index_add]
    exact Nat.div_eq_of_lt ((X.bound t).trans_le (Nat.pow_le_pow_right (by decide)
      (by omega : H+1 ≤ h+(k-1))))
  unfold term Meeting.eval
  apply if_neg
  intro he
  have e : Eligible X h k u p (get k u p) := he.1.1
  have ha : (get k u p).a / 2^(k-1) = 0 := hz _ (e.occupied 0)
  have hc : (get k u p).j / 2^(k-1) = 0 := hz _ (e.occupied 1)
  have hb' : (get k u p).b / 2^(k-1) = 0 := hz _ (e.occupied 2)
  exact (e.valid.first.resolve_left (by omega)) ⟨ha.trans hc.symm,hc.trans hb'.symm⟩

theorem sum_bill (d : D) (k : ℕ) (p : Fin 96) :
    ∑ e ∈ range (H+2), ∑ u ∈ X.occupied e,
      bill P L w m e (X.block e u).lo (X.block e u).hi (record P L X w m e u) d k p =
    ∑ u ∈ X.occupied (RankData.level P L d + k), term P L X w m d k u p := by
  let j := RankData.level P L d + k
  by_cases hj : j < H+2
  · rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · exact sum_congr rfl fun u hu => term_eq P L X w m d k u p hu
    · intro e _ he
      exact sum_eq_zero fun _ _ => if_neg he
  · have hh : H+1 < RankData.level P L d + k := by omega
    rw [sum_eq_zero (s := X.occupied (RankData.level P L d + k))
      (fun u _ => outside P L X w m d k u p hh)]
    refine sum_eq_zero fun e he => sum_eq_zero fun _ _ => ?_
    have := mem_range.mp he
    exact if_neg (by omega : e ≠ RankData.level P L d + k)

theorem sum_income :
    (∑ e ∈ range (H+2), ∑ u ∈ X.occupied e,
      income P L w m e (X.block e u).lo (X.block e u).hi (record P L X w m e u)) =
    ∑ d, w d * (∑ k ∈ range (Full.cap m), ∑ u ∈ X.occupied (RankData.level P L d + k),
      ∑ p, term P L X w m d k u p) := by
  unfold income
  simp_rw [sum_comm (t := (univ : Finset D))]
  refine sum_congr rfl fun d _ => ?_
  simp_rw [← mul_sum]
  apply congrArg (w d * ·)
  simp_rw [sum_comm (t := range (Full.cap m))]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [sum_comm (t := (univ : Finset (Fin 96)))]
  exact sum_congr rfl fun p _ => sum_bill P L X w m d k p

theorem balance (c : Fin n → A → ℝ) (x : Word n A) :
    Optimization.penalized P w c L m x X = (∑ i, c i (x i)) +
      (∑ d, w d * Layout.base P d) + ∑ e ∈ range (H+2), ∑ u ∈ X.occupied e,
        value P L X w m e u := by
  have hz (u : ℕ) : Turns.localFee P L w m (H+1) (X.block (H+1) u).lo
      (X.block (H+1) u).hi (Turns.memory _ u) = 0 := by
    refine sum_eq_zero fun d _ => if_neg fun a => ?_
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le (L.height_le _))) a.1
  dsimp only [value,charge]
  simp_rw [sum_sub_distrib]
  rw [sum_income,sum_range_succ (n := H+1) (f := fun e => ∑ u ∈ X.occupied e,
    Turns.localFee P L w m e (X.block e u).lo (X.block e u).hi (Turns.memory _ u)),
    sum_eq_zero (fun u _ => hz u),add_zero,Turns.sum_fee]
  unfold Optimization.penalized Optimization.estimate objective Layout.value evaluation
  simp only [mul_add,sum_add_distrib,← add_assoc,← add_sub_assoc]
  rfl

end
end IntervalSums.Prices
