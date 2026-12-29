/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateSolveCost
public import IntervalSums.EnumerateRecovery
public import IntervalSums.EnumerateSolution

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Combined operation bound for the compact solver

Visits include the rejected candidates, the sort, lookup chains
and recovery of all letters. A local test, evaluation of one tuple
price, comparison of two states, and a rational arithmetic operation
are still each treated as single operations.
-/
namespace IntervalSums.Enumerate
open Protocol Ordinary Optimization

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000
set_option exponentiation.threshold 8192

variable {n H D m R : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}
    [DecidableEq S] (hD : 0 < D) (s : Input S) (a : Input A)
    (judge : Test P X δ H D W) (roots : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ)

def outputAllowance (n H : ℕ) := 2*n*(((n+1)*(H+2)+1)^2+1)

/-- Serialize the result and count generation, sorting, scanning,
and an allowance for writing all letters, also on infeasible inputs. -/
def execute : Option (List A) × ℕ :=
  let v := counted hD s a judge roots f
  ((v.1.bind (fun z => extract z.1)).map List.ofFn,v.2 + outputAllowance n H)

theorem execute_eq :
    (execute hD s a judge roots f).1 = (word hD s a judge roots f).map List.ofFn := by
  simp only [execute,word,(counted_spec hD s a judge roots f).1]

theorem output_covered {t q} (h : (counted hD s a judge roots f).1 = some (t,q)) :
    writeCost t ≤ outputAllowance n H := by
  rw [(counted_spec hD s a judge roots f).1] at h
  exact write_bound (run_optimal hD s a judge roots f h).1

private theorem next {k b : ℕ} (h : b ≤ R^k) (hr : 2 ≤ R) : b+1 ≤ R^(k+1) := by
  have hp := Nat.one_le_pow k R (by omega)
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ hr)
  omega

theorem allowance_fit (p : Parameters n H D m R) : outputAllowance n H ≤ R^15 := by
  have hr := p.large
  have hn := p.cuts
  have h₁ : 2*n ≤ R^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : (n+1)*(H+2) ≤ R^5 := by
    rw [show 5 = 4+1 by rfl,pow_succ']
    exact Nat.mul_le_mul (by omega) p.height
  have h₃ := Nat.pow_le_pow_left (next h₂ (by omega)) 2
  rw [← pow_mul] at h₃
  rw [show 15 = 2+13 by rfl,pow_add]
  exact Nat.mul_le_mul h₁ (next h₃ (by omega))

private theorem combine {x y z : ℕ} (hr : 20 ≤ R)
    (hx : x ≤ R^4095) (hy : y ≤ R^4095) (hz : z ≤ R^4095) :
    x + 17*(y+1)^2 + z ≤ (R^4096)^2 := by
  have hp : 1 ≤ R^4095 := Nat.one_le_pow _ _ (by omega)
  rw [show 4096 = 4095+1 by rfl,pow_succ R 4095]
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hr) 2)
  apply le_trans (b := R^4095 + 17*(R^4095+1)^2 + R^4095)
  · gcongr
  generalize R^4095 = B at hp ⊢
  nlinarith

theorem execute_bound (p : Parameters n H D m R) (hs : s.data.length ≤ R)
    (ha : a.data.length ≤ R) :
    (execute hD s a judge roots f).2 ≤ (R^4096)^2 := by
  have ht := (tuples_bound judge hD s a p hs ha).mono (by decide : 3209 ≤ 4095)
  have hc := (counted_spec hD s a judge roots f).2
  have hr := p.large
  apply (Nat.add_le_add_right hc (outputAllowance n H)).trans
  exact combine hr ht.cost ht.count ((allowance_fit p).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

end IntervalSums.Enumerate
