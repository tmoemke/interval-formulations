/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceBase
public import IntervalSums.ServiceIntegral

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Intervals as a circulation

A forward arc from a to b carries the selection of request (a,b]. The
load at position j returns on the arc from j to j-1. The equality of
the two descriptions follows by telescoping in one direction and by
testing against a step potential in the other.
-/

namespace IntervalSums.Service
open Finset Flow Circulation
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {a b : I → ℕ}

def amount (a b : I → ℕ) (x : I → ℝ) (j : ℕ) : ℝ :=
  ∑ i, if a i < j ∧ j ≤ b i then x i else 0

def source (n : ℕ) (a : I → ℕ) : I ⊕ Fin n → ℕ :=
  Sum.elim a (fun j => j.val+1)

def target (n : ℕ) (b : I → ℕ) : I ⊕ Fin n → ℕ :=
  Sum.elim b (fun j => j.val)

def extend (n : ℕ) (a b : I → ℕ) (x : I → ℝ) : I ⊕ Fin n → ℝ :=
  Sum.elim x (fun j => amount a b x (j.val+1))

private theorem telescope {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) (g : ℕ → ℝ) :
    (∑ j : Fin n,
      if l < j.val+1 ∧ j.val+1 ≤ r then g (j.val+1) - g j.val else 0) = g r - g l := by
  let f := fun j => g (max l (min r j))
  calc
    _ = ∑ j : Fin n, (f (j.val+1) - f j.val) := by
      apply sum_congr rfl
      intro j _
      unfold f
      split
      · congr 2 <;> omega
      · have : max l (min r (j.val+1)) = max l (min r j.val) := by omega
        rw [this,sub_self]
    _ = ∑ j ∈ range n, (f (j+1) - f j) := Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) n
    _ = f n - f 0 := sum_range_sub f n
    _ = _ := by simp [f,min_eq_left hr,max_eq_right hlr]

theorem balanced_extend (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n) (x : I → ℝ) :
    Balanced (source n a) (target n b) (extend n a b x) := by
  intro g
  rw [Fintype.sum_sum_type]
  simp only [source,target,extend,Sum.elim_inl,Sum.elim_inr,amount,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro i _
  rw [← telescope (hab i) (hbn i) g, mul_sum, ← sum_add_distrib]
  apply sum_eq_zero
  intro j _
  split_ifs <;> ring

private theorem step {j l r : ℕ} (hlr : l ≤ r) :
    ((if j ≤ r then 1 else 0 : ℝ) - (if j ≤ l then 1 else 0)) =
    if l < j ∧ j ≤ r then 1 else 0 := by
  split_ifs <;> first | norm_num1; done | omega

theorem balanced_amount (hab : ∀ i, a i ≤ b i)
    {x : I ⊕ Fin n → ℝ} (hb : Balanced (source n a) (target n b) x)
    (j : Fin n) : amount a b (fun i => x (.inl i)) (j.val+1) = x (.inr j) := by
  let f := fun k : ℕ => if j.val+1 ≤ k then (1:ℝ) else 0
  have H := hb f
  rw [Fintype.sum_sum_type] at H
  have hl (i : I) : x (.inl i) * (f (target n b (.inl i)) - f (source n a (.inl i))) =
      if a i < j.val+1 ∧ j.val+1 ≤ b i then x (.inl i) else 0 := by
    change x (.inl i) * (f (b i) - f (a i)) = _
    simp only [f,step (hab i),mul_ite,mul_one,mul_zero]
  have hr (k : Fin n) : x (.inr k) * (f (target n b (.inr k)) - f (source n a (.inr k))) =
      if k = j then -x (.inr j) else 0 := by
    change x (.inr k) * (f k.val - f (k.val+1)) = _
    rw [← neg_sub]
    simp only [f, step (show k.val ≤ k.val+1 by omega)]
    split
    · rename_i h
      have : k = j := by omega
      simp [this]
    · rename_i h
      have : k ≠ j := by omega
      simp [this]
  simp only [hl,hr] at H
  simpa [amount] using (eq_neg_of_add_eq_zero_left H)

def unitCap (v : Bool) : ℕ := if v then 1 else 0

def select (r : ℝ) : Bool := decide (r = 1)

theorem select_exact {r : ℝ} {y : Bool}
    (h : 0 ≤ r ∧ r ≤ unitCap y) (hi : ∃ k : ℤ, r = k) :
    select r ≤ y ∧ bit (select r) = r := by
  rcases hi with ⟨k,rfl⟩
  have hl : 0 ≤ k := by exact_mod_cast h.1
  cases y with
  | false =>
    have hu : k ≤ 0 := by exact_mod_cast (show (k : ℝ) ≤ 0 by simpa [unitCap] using h.2)
    have : k = 0 := by omega
    simp [this,select,bit]
  | true =>
    have hu : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by simpa [unitCap] using h.2)
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl|rfl <;> simp [select,bit]

theorem integral_services {u : ℕ → ℕ} {y : I → Bool} {x : I → ℝ}
    (hab : ∀ i, a i ≤ b i) (hbn : ∀ i, b i ≤ n)
    (hy : ∀ i, 0 ≤ x i ∧ x i ≤ unitCap (y i))
    (hf : ∀ j, 1 ≤ j → j ≤ n → amount a b x j ≤ u j) :
    ∃ L : Law (I → Bool), L.Normal ∧
      L.Supports (fun z => z ≤ y ∧ Fits n a b u z) ∧
      ∀ i, L.avg (fun z => bit (z i)) = x i := by
  let c : I ⊕ Fin n → ℕ := Sum.elim (fun i => unitCap (y i)) (fun j => u (j.val+1))
  have hc : Bounded c (extend n a b x) := by
    intro e
    cases e with
    | inl i => exact hy i
    | inr j =>
      refine ⟨?_,hf (j.val+1) (by omega) (by omega)⟩
      change 0 ≤ amount a b x (j.val+1)
      exact sum_nonneg fun i _ => by split; exact (hy i).1; exact le_rfl
  obtain ⟨L,hn,hs,hm⟩ := integral (balanced_extend hab hbn x) hc
  let out := fun f : I ⊕ Fin n → ℝ => fun i : I => select (f (.inl i))
  have hbit (w : L.Ω) (hw : 0 < L.weight w) (i : I) :
      out (L.draw w) i ≤ y i ∧ bit (out (L.draw w) i) = L.draw w (.inl i) := by
    obtain ⟨_,hc',hi⟩ := hs w hw
    exact select_exact (hc' (.inl i)) (hi (.inl i))
  refine ⟨L.map out,hn,?_,?_⟩
  · intro w hw
    refine ⟨fun i => (hbit w hw i).1,?_⟩
    intro j hj hjn
    let k : Fin n := ⟨j-1,by omega⟩
    have hk : k.val+1 = j := by dsimp [k]; omega
    obtain ⟨hb,hcap,_⟩ := hs w hw
    rw [← hk]
    have h := (balanced_amount hab hb k).trans_le (hcap (.inr k)).2
    change load a b (out (L.draw w)) (k.val+1) ≤ _
    simpa only [amount,load,(fun i => (hbit w hw i).2),c,Sum.elim_inr] using h
  · intro i
    rw [Law.map_avg]
    exact (L.avg_congr (fun w hw => (hbit w hw i).2)).trans (hm (.inl i))

end
end IntervalSums.Service
