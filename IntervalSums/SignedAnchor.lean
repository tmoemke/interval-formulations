/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedShifts
public import IntervalSums.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Shift inequalities at arbitrary anchors

Under a uniform shift, every prescribed string of i bits that fits
inside the shift has exactly the same probability for every word.
The identity survives signed combinations. A record at distance i+1
requires such a string. The missing mass is nonnegative whenever we
can read the last K turns from a genuine local marginal. The readout
can concern any cut, including either endpoint of a query.
-/
namespace IntervalSums.Signed.ShiftRows
open Finset Classical Flow
noncomputable section

/-- All 2^i slices attain the common upper bound since the slices
partition the space of shifts. -/
theorem slice_exact {H h i : ℕ} (a b : ℕ) (fit : h + i ≤ H) (hb : b < 2^i) :
    ((range (2^H)).filter (fun c => (a+c) / 2^h % 2^i = b)).card * 2^i = 2^H := by
  let f (c : ℕ) := (a+c) / 2^h % 2^i
  let N (j : ℕ) := ((range (2^H)).filter (fun c => f c = j)).card
  have ht : ∑ j ∈ range (2^i), N j = 2^H := by
    have e (j) : N j = ∑ c ∈ range (2^H), if f c = j then 1 else 0 := by
      simp [N]
    simp_rw [e]
    rw [sum_comm]
    simp [f,Nat.mod_lt _ (Nat.two_pow_pos _)]
  have he : ∑ j ∈ range (2^i), N j * 2^i = ∑ _j ∈ range (2^i), 2^H := by
    rw [← sum_mul,ht,sum_const,card_range,smul_eq_mul,Nat.mul_comm]
  exact ((Shift.slice_count H h i a b fit).eq_or_lt.resolve_right fun hlt =>
    he.not_lt (sum_lt_sum (fun j _ => Shift.slice_count H h i a j fit)
      ⟨b,mem_range.mpr hb,hlt⟩))

variable {Ω : Type} [Fintype Ω] {H h K : ℕ} (p : Ω → ℝ) (a : Ω → ℕ)

omit [Fintype Ω] in
theorem prefix_average (ω : Ω) {i : ℕ} (fit : h+i ≤ H) (b : Bool) :
    average (weights H) (fun z =>
      if center a z / 2^h % 2^i = Shift.mask b i then 1 else 0) ω = 1 / 2^i := by
  have hb : Shift.mask b i < 2^i := by
    have := Nat.two_pow_pos i
    cases b <;> simp only [Shift.mask, ↓reduceIte,Bool.false_eq_true] <;> omega
  have hc := slice_exact (a ω) _ fit hb
  simp only [average,weights,center,mul_ite,mul_one,mul_zero]
  let f (j : ℕ) : ℝ := if (a ω + j) / 2^h % 2^i = Shift.mask b i then ((2:ℝ)^H)⁻¹ else 0
  rw [Fin.sum_univ_eq_sum_range f]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  field_simp
  exact_mod_cast hc

theorem prefix_signed (hp : ∑ ω, p ω = 1) {i : ℕ} (fit : h+i ≤ H) (b : Bool) :
    eval (spread (weights H) p) (fun z =>
      if center a z / 2^h % 2^i = Shift.mask b i then 1 else 0) = 1 / 2^i := by
  rw [spread_eval]
  simp only [eval,prefix_average a _ fit b,← sum_mul,hp,one_mul]


private theorem mask_succ (b : Bool) (i : ℕ) :
    Shift.mask b (i+1) % 2^i = Shift.mask b i := by
  cases b
  · simp [Shift.mask]
  have hp := Nat.two_pow_pos i
  simp only [Shift.mask,↓reduceIte,pow_succ]
  rw [show 2^i * 2 - 1 = 2^i + (2^i-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

private theorem indicator (b : Bool) (r i : ℕ) (fit : h+i ≤ H) (hi : i < K) :
    (if Shift.Records H h K r b (i+1) then (1:ℝ) else 0) =
      (if r / 2^h % 2^i = Shift.mask b i then 1 else 0) -
        (if i+1 = K then 0 else
          if r / 2^h % 2^(i+1) = Shift.mask b (i+1) then 1 else 0) := by
  have h₁ : 1 ≤ i+1 := by omega
  have h₂ : h + (i+1) ≤ H + 1 := by omega
  simp only [Shift.Records,h₁,h₂,Nat.succ_le_of_lt hi,true_and,Nat.add_sub_cancel]
  by_cases cap : i+1 = K
  · simp [cap]
  by_cases he : r / 2^h % 2^(i+1) = Shift.mask b (i+1)
  · have hm : r / 2^h % 2^i = Shift.mask b i := by
      rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ i)),he,mask_succ]
    simp [he,hm,cap]
  simp [he,cap]

/-- At the cap a record is the entire prefix event. Away from the cap
we subtract the next longer prefix. Only the very last turn of a tree
can extend past the random bits, and then only two masses are needed. -/
theorem inequalities_of_boundary (hp : ∑ ω, p ω = 1)
    (boundary : ∀ i : ℕ, h+i = H → i+1 < K → ∀ b : Bool,
      0 ≤ eval (spread (weights H) p) (fun z =>
        if center a z / 2^h % 2^(i+1) = Shift.mask b (i+1) then 1 else 0)) :
    ShiftInequalities (spread (weights H) p) (center a) H h K := by
  intro b i hi
  by_cases fit : h+i ≤ H
  · have he := prefix_signed p a hp fit b
    rw [← he]
    let w := spread (weights H) p
    have hex : 0 ≤ eval w (fun z => if i+1 = K then 0 else
        if center a z / 2^h % 2^(i+1) = Shift.mask b (i+1) then 1 else 0) := by
      by_cases cap : i+1 = K
      · simp [eval,cap]
      simp only [if_neg cap]
      rcases fit.eq_or_lt with h₀|h₀
      · exact boundary i h₀ (by omega) b
      · rw [show w = spread (weights H) p from rfl,
          prefix_signed p a hp (i := i+1) (h := h) (by omega) b]
        positivity
    apply le_trans (b := eval (spread (weights H) p) (fun z =>
      if Shift.Records H h K (center a z) b (i+1) then 1 else 0))
    · simp [eval]
    simp only [indicator b _ i fit hi,eval,mul_sub,sum_sub_distrib]
    exact sub_le_self _ hex
  have hn (r) : ¬Shift.Records H h K r b (i+1) := by
    rintro ⟨_,_,hh,_⟩
    omega
  simp only [if_neg (hn _),sum_const_zero]
  positivity


/-- Equal turn marginals suffice for both inequalities. No positivity
of the signed coefficients is used. -/
theorem of_matching_turns {X : Type} (L : Law X) (r : X → ℕ)
    (hp : ∑ ω, p ω = 1)
    (ht : ∀ g : Fin (2^K) → ℝ,
      L.avg (fun x => g (Turns.memory K (r x / 2^h))) =
        eval (spread (weights H) p) (fun z => g (Turns.memory K (center a z / 2^h)))) :
    ShiftInequalities (spread (weights H) p) (center a) H h K ∧
    ShiftInequalities L.weight (r ∘ L.draw) H h K := by
  have hs : ShiftInequalities (spread (weights H) p) (center a) H h K := by
    refine inequalities_of_boundary p a hp ?_
    intro i _ hi b
    have e := ht (fun u => if u.val % 2^(i+1) = Shift.mask b (i+1) then 1 else 0)
    simp only [Turns.suffix hi.le] at e
    rw [← e]
    exact L.avg_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl)
  refine ⟨hs,?_⟩
  intro b i hi
  have e := ht (fun u => if Shift.Records H h K (u.val * 2^h) b (i+1) then 1 else 0)
  simp only [← Turns.records (Nat.succ_le_of_lt hi),Law.avg,eval,mul_ite,mul_one,mul_zero] at e
  exact e.trans_le (hs b i hi)

/-- Apply the preceding result to the same sampler used by a rounding plan.
The two tests of the readout are deterministic statements on accepted trees
and on the support of the truthful draws at one shifted word. -/
theorem canonical {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {G : System S T} {ρ : S → ℝ} (L : Ω × Fin (2^H) → Law (Flow.Tree T))
    (hn : ∀ z, (L z).Normal)
    (F : G.Feasible ρ (Flow.System.signedTuples p (fun ω =>
      Law.mix (weights H ω) (nonneg H ω) (fun i => L (ω,i)))))
    (r : Flow.Tree T → ℕ) (read : (Fin (2^K) → ℝ) → T → ℝ)
    (hp : ∑ ω, p ω = 1)
    (hs : ∀ x, G.Accepted x → ∀ g, x.total (read g) = g (Turns.memory K (r x / 2^h)))
    (hw : ∀ z, (L z).Supports (fun x =>
      ∀ g, x.total (read g) = g (Turns.memory K (center a z / 2^h)))) :
    ShiftInequalities (spread (weights H) p) (center a) H h K ∧
    ShiftInequalities F.law.weight (r ∘ F.law.draw) H h K := by
  refine of_matching_turns p a F.law r hp ?_
  intro g
  rw [F.law.avg_congr (g := Flow.Tree.total (read g)) (fun j hj => (hs _ (F.supports j hj) g).symm),
    F.avg_total,Flow.System.signed_total,spread_eval]
  have he (z) : (L z).avg (Flow.Tree.total (read g)) =
      g (Turns.memory K (center a z / 2^h)) :=
    ((L z).avg_congr (g := fun _ => g (Turns.memory K (center a z / 2^h)))
      (fun j hj => hw z j hj g)).trans ((L z).avg_const (hn z) _)
  simp only [Law.mix_avg,he,eval,average]

end
end IntervalSums.Signed.ShiftRows
