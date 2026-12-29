/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the compact flow formulation

The estimate counts the nonnegative state and tuple masses and an
arbitrary number of additional inequalities. It gives absolute
constants for the exponential and polynomial factors. No magnitude
of an input scale or contribution occurs in the bound.
-/

namespace IntervalSums.Compact
open Protocol Optimization Classical
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000
set_option exponentiation.threshold 4096

def sizeParameter (n s a i rows : ℕ) := n + s + a + i + rows + 20

/-- An explicit absolute constant. The polynomial degree can in fact
be taken to be only 4096. -/
def sizeConstant : ℕ := 165388 * 2^20 * 4096

namespace Size
variable {R a b k j : ℕ}

private theorem first (ha : a ≤ R) : a ≤ R^1 := by rwa [pow_one]

private theorem product (ha : a ≤ R^k) (hb : b ≤ R^j) : a*b ≤ R^(k+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul ha hb

private theorem power (ha : a ≤ R^k) (j : ℕ) : a^j ≤ R^(k*j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha j

private theorem raise (hR : 2 ≤ R) (ha : a ≤ R^k) (h : k ≤ j) : a ≤ R^j :=
  ha.trans (Nat.pow_le_pow_right (by omega) h)

private theorem sum (hR : 2 ≤ R) (ha : a ≤ R^k) (hb : b ≤ R^k) : a+b ≤ R^(k+1) := by
  apply (Nat.add_le_add ha hb).trans
  rw [← Nat.mul_two,pow_succ]
  exact Nat.mul_le_mul_left _ hR

private theorem succ (hR : 2 ≤ R) (ha : a ≤ R^k) : a+1 ≤ R^(k+1) :=
  sum hR ha (Nat.one_le_pow _ _ (by omega))

private theorem state {n H d s : ℕ} (hn : n+1 ≤ R) (hs : s ≤ R)
    (hh : H+2 ≤ R^4) (hd : 2^d ≤ R) :
    Ordinary.stateBound n H d s ≤ R^18 :=
  product (product (product hh (power (first hn) 2)) (power (first hs) 2))
    (power (product hh (first hd)) 2)

private theorem tuple {n H d s : ℕ} (hR : 20 ≤ R)
    (hn : n+1 ≤ R) (hs : s ≤ R) (ha : a ≤ R) (hh : H+2 ≤ R^4) (hd : 2^d ≤ R) :
    Ordinary.tupleBound n H d s a ≤ R^59 := by
  have hr : 2 ≤ R := by omega
  have st := state hn hs hh hd
  have mv : n*a+3 ≤ R^3 := sum hr (product (first (by omega : n ≤ R)) (first ha))
    (raise hr (first (by omega : 3 ≤ R)) (by decide : 1 ≤ 2))
  exact product (product st mv) (succ hr (product st (succ hr st)))

private theorem tag {n m t : ℕ} (hR : 20 ≤ R) (hn : n+1 ≤ R)
    (hk : 2^(165388 * 2^m) ≤ R) (ht : t ≤ tagBound n m) :
    t+1 ≤ R^1026 := by
  have hw : 4 * (5*n+1) ≤ R^2 :=
    calc
      _ ≤ 20 * (n+1) := by omega
      _ ≤ R*R := Nat.mul_le_mul hR hn
      _ = R^2 := (pow_two _).symm
  exact succ (by omega) (ht.trans (product (first hk) (power hw 512)))

/-- All factors are dominated by powers of a common base. The
auxiliary rows may include any further imposed linear inequalities. -/
theorem count {n H d s m t rows : ℕ} (hR : 20 ≤ R)
    (hn : n+1 ≤ R) (hs : s ≤ R) (ha : a ≤ R) (hrows : rows ≤ R)
    (hh : H+2 ≤ R^4) (hd : 2^d ≤ R)
    (hk : 2^(165388 * 2^m) ≤ R) (ht : t ≤ tagBound n m) :
    Ordinary.stateBound n H d s * (t+1) +
      Ordinary.tupleBound n H d s a * (t+1)^3 + rows ≤ R^4096 := by
  have hr : 2 ≤ R := by omega
  have htag := tag hR hn hk ht
  have st := product (state hn hs hh hd) htag
  have tr := product (tuple hR hn hs ha hh hd) (power htag 3)
  have both := sum hr (raise hr st (by decide : 18+1026 ≤ 59+1026*3)) tr
  exact raise hr (sum hr both (raise hr (first hrows) (by decide))) (by decide)

variable {ε : ℝ} {n i H : ℕ}

private theorem precision (he : 0 < ε) (he' : ε ≤ 1) :
    2^Scale.digits (ε/2) ≤ (2:ℕ)^exponent ε := by
  have h : (2:ℝ)^Scale.digits (ε/2) ≤ 2^exponent ε :=
    (Scale.digits_bound (by positivity : 0 < ε/2) (by linarith)).le.trans (by
      rw [div_le_iff₀ (by positivity : 0 < ε/2)]
      linarith [resolution_bound he])
  exact_mod_cast h

private theorem height (he : 0 < ε)
    (hh : H ≤ Scale.height n i (8*n / (ε/2))) (hR : 20 ≤ R)
    (hn : n+2 ≤ R) (hi : i ≤ R) (hm : 2^exponent ε ≤ R) : H+2 ≤ R^4 := by
  have hr : 2 ≤ R := by omega
  have hn' : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hc : ⌈8 * (n:ℝ) / (ε/2)⌉₊ ≤ n * 2^exponent ε := by
    apply Nat.ceil_le.mpr
    push_cast
    rw [div_le_iff₀ (by positivity : 0 < ε/2)]
    have he'' := mul_le_mul_of_nonneg_left (resolution_bound he) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hc' : Nat.clog 2 ⌈8 * (n:ℝ) / (ε/2)⌉₊ ≤ n * 2^exponent ε :=
    Nat.clog_le_of_le_pow (hc.trans Nat.lt_two_pow_self.le)
  unfold Scale.height at hh
  refine (Nat.add_le_add_right hh 2).trans ?_
  rw [Nat.add_right_comm]
  exact sum hr (raise hr (first (by omega : Nat.clog 2 n + 2 ≤ R)) (by decide : 1 ≤ 3))
    (product (first hi) (hc'.trans (product (first (by omega : n ≤ R)) (first hm))))

/-- A natural-valued estimate before converting the resolution to a
real exponent. -/
theorem natural_bound {s t rows : ℕ} (he : 0 < ε) (he' : ε ≤ 1)
    (hh : H ≤ Scale.height n i (8*n / (ε/2))) (ht : t ≤ tagBound n (exponent ε)) :
    Ordinary.stateBound n H (Scale.digits (ε/2)) s * (t+1) +
      Ordinary.tupleBound n H (Scale.digits (ε/2)) s a * (t+1)^3 + rows ≤
      (sizeParameter n s a i rows * 2^(165388 * 2^exponent ε))^4096 := by
  let R := sizeParameter n s a i rows * 2^(165388 * 2^exponent ε)
  have hlo : n+s+a+i+rows+20 ≤ R := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hk : 2^(165388 * 2^exponent ε) ≤ R :=
    Nat.le_mul_of_pos_left _ (by unfold sizeParameter; omega)
  have hm : 2^exponent ε ≤ R :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 165388)).trans (Nat.lt_two_pow_self.le.trans hk)
  exact count (by omega : 20 ≤ R) (by omega) (by omega) (by omega) (by omega)
    (height he hh (by omega) (by omega) (by omega) hm)
    ((precision he he').trans hm) hk ht

theorem real_bound {N b : ℕ} (he : 0 < ε) (he' : ε ≤ 1)
    (h : b ≤ (N * 2^(165388 * 2^exponent ε))^4096) :
    (b:ℝ) ≤ (2:ℝ)^((sizeConstant:ℝ)/ε) * (N:ℝ)^4096 := by
  refine (Nat.cast_le (α := ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_comm,← pow_mul,
    ← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [le_div_iff₀ he]
  have hr := (lt_div_iff₀ he).mp (resolution_size he he')
  unfold sizeConstant
  push_cast
  linarith

end Size

variable {n : ℕ} {A S I D : Type} [Fintype I] [Fintype D]
    (P : Instance n A S I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (w : D → ℝ) [Fintype A] [Fintype S]

abbrev FlowState := Decorated.State n U.H (Scale.digits (ε/2)) S (Tag n (exponent ε))

/-- The state and tuple count, with arbitrary further rows. In
particular, taking one row includes the penalty constraint of the
fixed-weight formulation. The two exponents are absolute. -/
theorem flow_size (rows : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    ((Fintype.card (FlowState P U) + Fintype.card (Tuple P U w) + rows : ℕ) : ℝ) ≤
      (2:ℝ)^((sizeConstant:ℝ)/ε) *
        (sizeParameter n (Fintype.card S) (Fintype.card A) (Fintype.card I) rows : ℝ)^4096 := by
  have hd := Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)
  apply Size.real_bound he he'
  apply le_trans _ (Size.natural_bound he he' (Scale.short P U) (tag_size n (exponent ε)))
  exact Nat.add_le_add_right
    (Nat.add_le_add (Decorated.state_bound hd) (Decorated.tuple_bound hd)) _

/-- Uniform version using the same constant in both exponents. -/
theorem flow_size_uniform (rows : ℕ) (he : 0 < ε) (he' : ε ≤ 1) :
    ((Fintype.card (FlowState P U) + Fintype.card (Tuple P U w) + rows : ℕ) : ℝ) ≤
      (2:ℝ)^((sizeConstant:ℝ)/ε) *
        (sizeParameter n (Fintype.card S) (Fintype.card A) (Fintype.card I) rows : ℝ)^sizeConstant := by
  apply (flow_size P U w rows he he').trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_right₀ _ (by decide : 4096 ≤ sizeConstant)
  unfold sizeParameter
  push_cast
  linarith

/-- The scan of the dynamic program visits each listed tuple once. -/
theorem visits_size (c : Fin n → A → ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ((run P U w c).visits : ℝ) ≤ (2:ℝ)^((sizeConstant:ℝ)/ε) *
      (sizeParameter n (Fintype.card S) (Fintype.card A) (Fintype.card I) 0 : ℝ)^4096 := by
  refine le_trans ?_ (flow_size P U w 0 he he')
  apply Nat.cast_le.mpr
  rw [run,Flow.System.solve_visits_card _ _ _ (listed P U w) (Finset.nodup_toList _),Nat.add_zero]
  exact Nat.le_add_left _ _

end
end IntervalSums.Compact
