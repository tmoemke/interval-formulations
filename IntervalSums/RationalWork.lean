/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalStartup
public import IntervalSums.RationalLocalRun
public import IntervalSums.RationalDP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Total operation allowance from the rational input

Charge a table transformation even for each individual operation of
the local routines. This allows scales and units to be recomputed.
The remaining primitives are arithmetic, score evaluation, indexing
and access to finite input tables.
-/
namespace IntervalSums.Enumerate.Data
open Protocol Optimization Compact

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

def length (n s a i z : ℕ) := n + s + a + i + z + 1024

local notation "N₁" => length n s.data.length a.data.length q.data.length (Fintype.card Z)
local notation "result" => d.solve ε q hn he he' s a w c
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

def measured (d : Data P) (ε : ℚ) (q : Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (s : Input S) (a : Input A) (w : Z → ℚ) (c : Fin n → A → ℚ) : Option (List A) × ℕ :=
  let v := Local.solve (d.prices ε q hn he he' w) (d.units ε q) (ε/2/8) (depth ε)
    (bits_pos he he') s a c
  (v.1,Counted.arithmetic q.data.length (depth ε) (Fintype.card Z) v.2 Local.visitOps)

local notation "out" => d.measured ε q hn he he' s a w c

theorem measured_eq : out = ((result).1,
    Counted.arithmetic q.data.length (depth ε) (Fintype.card Z) (result).2 Local.visitOps) := by
  simp only [measured,Local.solve_eq,solve]

theorem operations {N : ℕ} (hN : N₁ ≤ N) : Within (budget N ε) (out).2 8250 := by
  let R := budget N ε
  have hb : N₁ ≤ R := hN.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  unfold length at hb hN
  have hr : 1024 ≤ R := by omega
  have hi : q.data.length = Fintype.card I := q.read.length
  have hp : 0 < (ε:ℝ) := by exact_mod_cast he
  have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
  have hv : Within R (result).2 8192 := by
    obtain ⟨U,hD,j,r,f,_,hs⟩ := d.specified ε q hn he he' s a w c
    have p := parameters (N:=N) hp hp' (Scale.short P U) (by omega)
    rw [hs]
    have hw := execute_bound hD s a j r f p (by omega) (by omega)
    rw [← pow_mul] at hw
    exact hw
  have hm : 2^depth ε ≤ R := by
    rw [depth_eq]
    have hk : 2^(165388 * 2^exponent ε) ≤ R := Nat.le_mul_of_pos_left _ (by omega)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans (Nat.lt_two_pow_self.le.trans hk)
  have ht : Within R (Local.visitOps (depth ε) (Fintype.card Z)) 12 :=
    Local.visitOps_le (by omega) hm (by omega)
  obtain ⟨h₁,h₂⟩ := Counted.overhead (i:=q.data.length) hr (by omega)
  rw [d.measured_eq]
  exact Within.raise (by omega) (Within.add (by omega) h₁ (hv.mul (ht.mul h₂))) (by decide)

end IntervalSums.Enumerate.Data

