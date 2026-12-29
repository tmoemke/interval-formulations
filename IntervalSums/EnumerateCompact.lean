/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateSourceCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generation bound at the precision of the compact solver
-/
namespace IntervalSums.Enumerate
open Enumeration Protocol Optimization Compact

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000
set_option exponentiation.threshold 4096

variable {n H D m R : ℕ} {S A I Z : Type} {s : Input S} {a : Input A} {ε : ℝ}

noncomputable def budget (N : ℕ) (ε : ℝ) := N * 2^(165388 * 2^exponent ε)

theorem parameters {N i : ℕ} (he : 0 < ε) (he' : ε ≤ 1)
    (hh : H ≤ Scale.height n i (8*n / (ε/2))) (hn : n+i+20 ≤ N) :
    Parameters n H (Scale.digits (ε/2)) (exponent ε) (budget N ε) := by
  let R := budget N ε
  have hn' : N ≤ R := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hk : 2^(165388 * 2^exponent ε) ≤ R := Nat.le_mul_of_pos_left _ (by omega)
  have hm : 2^exponent ε ≤ R :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans (Nat.lt_two_pow_self.le.trans hk)
  change Parameters _ _ _ _ R
  refine ⟨by omega,by omega,?_,?_,hk⟩
  · have hc : ⌈8 * (n:ℝ) / (ε/2)⌉₊ ≤ n * 2^exponent ε := by
      apply Nat.ceil_le.mpr
      push_cast
      rw [div_le_iff₀ (by positivity : 0 < ε/2)]
      have := mul_le_mul_of_nonneg_left (resolution_bound he) (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have hc' : Nat.clog 2 ⌈8 * (n:ℝ) / (ε/2)⌉₊ ≤ R^2 := by
      rw [pow_two]
      exact Nat.clog_le_of_le_pow ((hc.trans (Nat.mul_le_mul (by omega) hm)).trans
        Nat.lt_two_pow_self.le)
    have h₁ : i * Nat.clog 2 ⌈8 * (n:ℝ) / (ε/2)⌉₊ ≤ R^3 := by
      rw [show 3 = 2+1 by rfl,pow_succ']
      exact Nat.mul_le_mul (by omega) hc'
    have h₂ : Nat.clog 2 n + 2 ≤ R^3 := by
      have hv : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
      exact (by omega : Nat.clog 2 n + 2 ≤ R).trans
        (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 3))
    unfold Scale.height at hh
    rw [show 4 = 3+1 by rfl,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_left _ (by omega : 2 ≤ R))
    omega
  · have hd : (2:ℝ)^Scale.digits (ε/2) ≤ 2^exponent ε :=
      (Scale.digits_bound (by positivity : 0 < ε/2) (by linarith)).le.trans (by
        rw [div_le_iff₀ (by positivity : 0 < ε/2)]
        linarith [resolution_bound he])
    exact (by exact_mod_cast hd : 2^Scale.digits (ε/2) ≤ 2^exponent ε).trans hm

variable [Fintype I] (P : Instance n A S I Z)
    (U : Scale.Reduction n (Scale.scales P) (ε/2)) (s : Input S) (a : Input A)
    (he : 0 < ε) (he' : ε ≤ 1)

local notation "d₀" => Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)
local notation "v₀" => sources n U.H (exponent ε) (d₀) s
local notation "t₀" => candidates n U.H (exponent ε) (d₀) s a
local notation "size₀" => sizeParameter n s.data.length a.data.length (Fintype.card I) 0

include he he'

theorem compact_fits :
    (v₀).Fits (budget size₀ ε) 1065 ∧ (t₀).Fits (budget size₀ ε) 3208 := by
  have p := parameters (N := size₀) he he' (Scale.short P U) (by unfold sizeParameter; omega)
  have hn : size₀ ≤ budget size₀ ε := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hs : s.data.length ≤ budget size₀ ε :=
    (by unfold sizeParameter; omega : s.data.length ≤ size₀).trans hn
  have ha : a.data.length ≤ budget size₀ ε :=
    (by unfold sizeParameter; omega : a.data.length ≤ size₀).trans hn
  exact ⟨p.sources_fit _ hs,p.candidates_fit _ hs ha⟩

/-- Generate sources and all candidate transitions, and inspect each
candidate once. The visit count excludes the internals of the tests. -/
theorem compact_generation :
    (((v₀).visits + (t₀).visits + (t₀).entries.length : ℕ) : ℝ) ≤
      (2:ℝ)^((sizeConstant:ℝ)/ε) * (size₀:ℝ)^4096 := by
  obtain ⟨hv,ht⟩ := compact_fits P U s a he he'
  have hv' := (hv.mono (by decide : 1065 ≤ 4095)).cost
  have ht' := ht.mono (by decide : 3208 ≤ 4095)
  apply Size.real_bound he he'
  change _ ≤ (budget size₀ ε)^4096
  rw [show 4096 = 4095+1 by rfl,pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ ht.base)
  have := ht'.cost
  have := ht'.count
  omega

end IntervalSums.Enumerate
