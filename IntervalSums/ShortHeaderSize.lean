/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ShortHeader

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting the short headers and their physical rows

A node stores r groups of K optional records. The two length exponents
per record use O(log n + K²) bits per group in total, by the elementary
bound on the square of a binary logarithm. All endpoint cells, root
displacements and tags fit in the remaining header allowance.
-/
namespace IntervalSums.Upper.ShortHeader
open Finset Mixed Lower
noncomputable section

/-- Per group the K slots are available to arbitrary distances and heights. -/
abbrev Family (n m P r : ℕ) := Fin r → Fin (Full.cap m) → Option (Code n m P)

theorem square_clog {v : ℕ} (hv : 0 < v) : (Nat.clog 2 v)^2 ≤ 8*v := by
  let L := Nat.clog 2 v
  have hh : 2^L ≤ 2*v := by
    rcases lt_or_ge 1 v with h|h
    · have hp : 0 < L := Nat.clog_pos (by decide : 1 < 2) h
      have hb : 2^(L-1) < v := Nat.pow_pred_clog_lt_self 2 h
      rw [show L = L-1+1 by omega,pow_succ]
      omega
    have : v = 1 := by omega
    subst v
    unfold L
    decide
  have h : L ≤ 2 * 2^(L/2) := by
    have := Nat.lt_two_pow_self (n := L/2)
    omega
  apply (Nat.pow_le_pow_left h 2).trans
  rw [mul_pow,← pow_mul]
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L/2*2 ≤ L from Nat.div_mul_le_self _ _)
  omega

theorem code_count (n m P : ℕ) :
    Fintype.card (Option (Code n m P)) ≤
      2^(2 * Nat.clog 2 (Packets.digits n) + 8 * budget m P) := by
  let K := Full.cap m
  let L := Nat.clog 2 (Packets.digits n)
  let b := budget m P
  have hd : Packets.digits n ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hx : Fintype.card (Code n m P) ≤ 2^(K+(4*K+1+2)+(L+L+(3+(b+b)))) := by
    simp only [Code,Tag,Fintype.card_prod,Fintype.card_fin,pow_add]
    rw [← pow_add 2 (4*K) 1]
    exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.mul_le_mul Nat.lt_two_pow_self.le (by decide)))
      (Nat.mul_le_mul (Nat.mul_le_mul hd hd) (Nat.mul_le_mul (by decide) le_rfl))
  rw [Fintype.card_option]
  apply (Nat.add_le_add_right hx 1).trans
  apply (Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) ?_))
  have hk : K+10 ≤ b := by
    unfold b budget
    exact (show K+10 ≤ P + Full.cap m + 10 by unfold K; omega).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  omega

theorem family_count (n m P r : ℕ) :
    Fintype.card (Family n m P r) ≤
      2^((16 * Packets.digits n + 24 * ((P + Full.cap m + 10) * (m+1)^2)) * r) := by
  unfold Family
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left (code_count n m P) _) _).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  have hd := square_clog (show 0 < Packets.digits n from Nat.succ_pos _)
  let K := Full.cap m
  let L := Nat.clog 2 (Packets.digits n)
  have he : 2*L*K ≤ 16 * Packets.digits n + 2*K^2 := by
    rcases le_total L K with h|h
    · have := Nat.mul_le_mul_right K h
      nlinarith
    have := Nat.mul_le_mul_left L h
    change L^2 ≤ _ at hd
    rw [sq] at hd
    nlinarith
  have hk : K = 2*(m+1) := rfl
  change (2*L + 8*budget m P) * K ≤ _
  rw [add_mul]
  apply (Nat.add_le_add_right he _).trans
  have hh : (m+1)^2 ≤ (P + Full.cap m + 10) * (m+1)^2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [hk,budget]
  nlinarith

theorem digits_bound (n : ℕ) : Packets.digits n ≤ U₀ n := by
  have hh : 5*n+1 ≤ 2^(3 + Nat.clog 2 (n+2)) := by
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
    omega
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hh
  unfold Packets.digits U₀
  omega

theorem allowance {n N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P r b : ℕ) :
    (Nat.card (Family n m P r) : ℝ) ≤
      (2:ℝ)^(((208*r : ℕ) : ℝ) * (logTwo N + overhead P m b)) := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le (α := ℝ) |>.mpr (family_count n m P r)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hd := (Nat.cast_le (α := ℝ) |>.mpr (digits_bound n)).trans (input_bound hn hN)
  have ho : headers P m ≤ overhead P m b := by
    have hh : 0 ≤ logTwo (P + Full.cap m + 10 : ℝ) :=
      log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) (Full.cap m)])
    have hs : 0 ≤ seeds P m := sum_nonneg fun _ _ => sq_nonneg _
    have hr : 0 ≤ raw P m := by unfold raw; positivity
    have he : 0 ≤ extras m b := by unfold extras; positivity
    unfold overhead
    linarith
  have hp : 0 ≤ headers P m := by unfold headers; positivity
  push_cast
  rw [mul_right_comm (208:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold headers at hp ho
  linarith

/-- Input data for one source and the block containing its reference.
The latter may coincide with the source. -/
structure Occurrence (n m : ℕ) (v : ℝ) where
  tag : Tag m
  l : ℝ
  r : ℝ
  l' : ℝ
  r' : ℝ
  start : 0 ≤ l
  order : l ≤ r
  span : r-l ≤ 5*n
  start' : 0 ≤ l'
  lower : l' ≤ v
  upper : v ≤ r'
  span' : r'-l' ≤ 5*n
  touch : r = l' ∨ r' = l ∨ l = l'

/-- Actual rank blocks give the required geometric bounds in any
separated coordinate with the stated endpoint bound. A reference in
the source itself is represented by taking both blocks equal. -/
def Occurrence.ofBlocks {n m : ℕ} (tag : Tag m) (T : ℕ → ℝ)
    (ht : Anchor.Separated T) (hz : 0 ≤ T 0) (hend : T (n+1) ≤ 5*n)
    (B C : Marks.Block) (hb : B.hi ≤ n) (hc : C.hi ≤ n)
    (touch : B.hi+1 = C.lo ∨ C.hi+1 = B.lo ∨ B.lo = C.lo)
    (v : ℕ) (hl : C.lo ≤ v) (hu : v ≤ C.hi+1) : Occurrence n m (T v) := by
  have pos (j : ℕ) := hz.trans (ht.strict.monotone (Nat.zero_le j))
  have span (X : Marks.Block) (h : X.hi ≤ n) : T (X.hi+1) - T X.lo ≤ 5*n :=
    (sub_le_self _ (pos _)).trans ((ht.strict.monotone (Nat.succ_le_succ h)).trans hend)
  refine ⟨tag,T B.lo,T (B.hi+1),T C.lo,T (C.hi+1),pos _,
    ht.strict.monotone (B.nonempty.trans (Nat.le_succ _)),span B hb,pos _,
    ht.strict.monotone hl,ht.strict.monotone hu,span C hc,?_⟩
  exact touch.imp (congrArg T) (fun h => h.imp (congrArg T) (congrArg T))

def Occurrence.view {n m : ℕ} {v : ℝ} (P : ℕ) (O : Occurrence n m v) : View m :=
  absolute P O.tag O.l O.r (max (O.r-O.l) (O.r'-O.l'))

/-- All occupied slots can be decoded simultaneously at prescribed
reference cuts. Empty slots remain empty. -/
theorem pack_family {n m r : ℕ} (P : ℕ) (v : Fin r → Fin (Full.cap m) → ℝ)
    (O : ∀ i j, Option (Occurrence n m (v i j))) :
    ∃ W : Family n m P r, ∀ i j,
      (W i j).map (fun w => decode w (v i j)) = (O i j).map (Occurrence.view P) := by
  have h (i j) : ∃ w : Option (Code n m P),
      w.map (fun x => decode x (v i j)) = (O i j).map (Occurrence.view P) := by
    cases O i j with
    | none => exact ⟨none,rfl⟩
    | some a =>
      obtain ⟨w,hw⟩ := pack_touching P a.tag a.start a.order a.span a.start' a.lower a.upper
        a.span' a.touch
      exact ⟨some w,congrArg some hw⟩
  choose W hW using h
  exact ⟨W,hW⟩

abbrev Index (n m P r : ℕ) := Family n m P r × PhysicalSeeds m P

/-- Count a polynomial in the joint family of short header codes,
comparison seeds and physical rows. The allocation and physical naming
parameters may vary with all the codes. -/
theorem size (a r e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : Index n (height a Q) (moment p n Q) r → AllocationFamily (height a Q))
        (H : Index n (height a Q) (moment p n Q) r → PhysicalHeaders (height a Q)),
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := physical_size a 0 (208*r) e
  exact ⟨C,fun p n N Q hn hN hQ h =>
    hC p n N Q hn hN hQ h _ (allowance hn hN _ _ r 0)⟩

end
end IntervalSums.Upper.ShortHeader
