/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerRows
public import IntervalSums.ParityAux

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Quadratic costs of the parity system

A violating assignment costs at least one for either choice of auxiliary
bit. On the extended assignment the cost vanishes whenever the equation
is satisfied. The four indices of each row are in strictly increasing
order, as required by the interval product construction.
-/
namespace IntervalSums.Lower.Parity
open Finset
noncomputable section
open Classical

variable {N M k : ℕ} (I : Fin M → Finset (Fin N)) (c : Bits M)

def asReal (b : Bool) : ℝ := if b then 1 else 0
def realBits (z : Bits N) (i : Fin N) := asReal (z i)
def first (u : Bits (N+M)) : Bits N := fun i => u (Fin.castAdd M i)

def cost (e : Fin M) (u : Bits (N+M)) : ℝ :=
  ((count I (first u) e : ℝ) - 2 * asReal (u (Fin.natAdd N e)) - asReal (c e)) ^ 2

def Models (E : System (N+M) M) :=
  ∀ (e : Fin M) (u : Bits (N+M)), (E e).square (realBits u) = cost I c e u

def Gap : Prop :=
  ∀ z : Bits N, M ≤ 4 * (univ.filter fun e => decide (Odd (count I z e)) ≠ c e).card

theorem realBits_cube (z : Bits N) : Cube (realBits z) := by
  intro i
  cases h : z i <;> simp [realBits, asReal, h]

theorem cube_realBits {v : Fin N → ℝ} (hv : Cube v) : ∃ z, v = realBits z := by
  refine ⟨fun i => decide (v i = 1), ?_⟩
  ext i
  rcases hv i with h|h <;> simp [h, realBits, asReal]

theorem ordered_triple {S : Finset (Fin N)} (hS : S.card = 3) :
    ∃ i j l, i < j ∧ j < l ∧ S = {i,j,l} := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hS
  have H (a b d : Fin N) (hab : a < b) (had : a ≠ d) (hbd : b ≠ d) :
      ∃ i j l, i < j ∧ j < l ∧ ({a,b,d} : Finset (Fin N)) = {i,j,l} := by
    rcases lt_or_gt_of_ne hbd with h|h
    · exact ⟨a,b,d,hab,h,rfl⟩
    rcases lt_or_gt_of_ne had with g|g
    · exact ⟨a,d,b,g,h,by rw [pair_comm b d]⟩
    exact ⟨d,a,b,g,hab,by rw [pair_comm b d, insert_comm a d]⟩
  rcases lt_or_gt_of_ne hxy with h|h
  · exact H x y z h hxz hyz
  · rw [insert_comm x y]
    exact H y x z h hyz hxz

theorem count_real (z : Bits N) (e : Fin M) :
    (count I z e : ℝ) = ∑ i ∈ I e, asReal (z i) := by
  simp only [count, asReal, sum_boole]

theorem exists_models (h3 : ∀ e, (I e).card = 3) : ∃ E, Models I c E := by
  choose i j l hij hjl he using fun e => ordered_triple (h3 e)
  let E : System (N+M) M := fun e => {
    i := Fin.castAdd M (i e)
    j := Fin.castAdd M (j e)
    k := Fin.castAdd M (l e)
    v := Fin.natAdd N e
    ij := hij e
    jk := hjl e
    kv := by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega
    rhs := c e }
  refine ⟨E, fun e u => ?_⟩
  have h₁ := (hij e).ne
  have h₂ := (hjl e).ne
  have h₃ := ((hij e).trans (hjl e)).ne
  rw [cost, count_real, he]
  rw [sum_insert (by simp [h₁,h₃]), sum_insert (by simp [h₂]), sum_singleton, ← add_assoc]
  rfl

theorem count_cases (h3 : ∀ e, (I e).card = 3) (z : Bits N) (e : Fin M) :
    count I z e = 0 ∨ count I z e = 1 ∨ count I z e = 2 ∨ count I z e = 3 := by
  have h : count I z e ≤ 3 := (card_filter_le _ _).trans_eq (h3 e)
  omega

theorem factor_count (z : Bits N) (e : Fin M) :
    factor I c z e = signBit (c e) * (-1) ^ count I z e := by
  rw [factor, count, ← prod_const, prod_filter]
  rfl

theorem cost_extend (z : Bits N) (e : Fin M) :
    cost I c e (extend I z) = ((count I z e : ℝ) -
      2 * asReal (decide (2 ≤ count I z e)) - asReal (c e)) ^ 2 := by
  have h : first (extend I z) = z := funext (extend_left I z)
  rw [cost, h, extend_right]

theorem cost_local (e : Fin M) : Local (I e) (fun z => cost I c e (extend I z)) := by
  intro z y h
  dsimp only
  rw [cost_extend, cost_extend, count_eq I h]

theorem cost_zero (h3 : ∀ e, (I e).card = 3) (e : Fin M) (z : Bits N)
    (hz : factor I c z e = 1) : cost I c e (extend I z) = 0 := by
  rw [cost_extend]
  rw [factor_count] at hz
  revert hz
  rcases count_cases I h3 z e with h|h|h|h <;> cases hc : c e <;>
    norm_num [h, signBit, asReal]

theorem cost_violation (h3 : ∀ e, (I e).card = 3) (e : Fin M) (u : Bits (N+M))
    (hbad : decide (Odd (count I (first u) e)) ≠ c e) : 1 ≤ cost I c e u := by
  rw [cost]
  revert hbad
  rcases count_cases I h3 (first u) e with h|h|h|h <;> cases hc : c e <;>
    norm_num [h, Nat.odd_iff, asReal] <;>
    split <;> norm_num

theorem cost_upper (h3 : ∀ e, (I e).card = 3) (e : Fin M) (u : Bits (N+M)) :
    cost I c e u ≤ 9 := by
  have hb (b : Bool) : 0 ≤ asReal b ∧ asReal b ≤ 1 := by cases b <;> simp [asReal]
  have h : count I (first u) e ≤ 3 := (card_filter_le _ _).trans_eq (h3 e)
  have hr : (count I (first u) e : ℝ) ≤ 3 := by exact_mod_cast h
  rw [cost]
  have hs := hb (u (Fin.natAdd N e))
  have ht := hb (c e)
  have hn := Nat.cast_nonneg (α := ℝ) (count I (first u) e)
  nlinarith [mul_nonneg (show 0 ≤ 3 - ((count I (first u) e : ℝ) -
    2 * asReal (u (Fin.natAdd N e)) - asReal (c e)) by linarith)
    (show 0 ≤ 3 + ((count I (first u) e : ℝ) -
    2 * asReal (u (Fin.natAdd N e)) - asReal (c e)) by linarith)]

variable {I c} {E : System (N+M) M}

theorem Models.sound (hE : Models I c E) (h3 : ∀ e, (I e).card = 3) (hg : Gap I c) :
    Sound E := by
  intro v hv
  obtain ⟨u,rfl⟩ := cube_realBits hv
  let bad := fun e => decide (Odd (count I (first u) e)) ≠ c e
  have hg' : (M : ℝ) ≤ 4 * (univ.filter bad).card := by exact_mod_cast hg (first u)
  have h : (∑ e, if bad e then (1:ℝ) else 0) ≤ ∑ e, (E e).square (realBits u) := by
    refine sum_le_sum fun e _ => ?_
    split
    · rw [hE e u]
      exact cost_violation I c h3 e u ‹_›
    · exact sq_nonneg _
  rw [sum_boole] at h
  unfold quadratic
  linarith

theorem Models.upper (hE : Models I c E) (h3 : ∀ e, (I e).card = 3)
    {v : Fin (N+M) → ℝ} (hv : Cube v) : quadratic E v ≤ 9*M := by
  obtain ⟨u,rfl⟩ := cube_realBits hv
  have h := sum_le_sum (s := univ) (fun e _ =>
    (hE e u).trans_le (cost_upper I c h3 e u))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold quadratic
  linarith [Nat.cast_nonneg (α := ℝ) M]

theorem Models.signed_quadratic (hE : Models I c E) (h3 : ∀ e, (I e).card = 3)
    (hI : Expands I k) (hk : 1 ≤ k) :
    ∑ u, signed I c k u * quadratic E (realBits u) = -(M:ℝ) / 8 := by
  have hzero (e : Fin M) : ∑ u, signed I c k u * (E e).square (realBits u) = 0 := by
    rw [signed_sum I c (fun u => (E e).square (realBits u))]
    simp only [hE _ _]
    exact raw_satisfies c hI hk e (by rw [h3]; omega)
      (cost_local I c e) (cost_zero I c h3 e)
  simp only [quadratic, mul_sub, mul_sum, sum_sub_distrib]
  rw [sum_comm, sum_eq_zero (fun e _ => hzero e), ← sum_mul, signed_mass c hI]
  ring

end
end IntervalSums.Lower.Parity
