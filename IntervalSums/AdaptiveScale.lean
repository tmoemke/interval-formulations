/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Changing the scale at recursive cuts (Corollary 13)

A pair of profiles is stored as integer heights. The unit is δ times the
current scale. The exact load is a separate argument of the proof relation
and never enters the state. Same-scale restrictions, even adaptive ones,
do not incur an error. On a change of scale the two reports share one
uncertainty bound W (in the application W = C*h).
-/

namespace IntervalSums.AdaptiveScale

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
variable {m n W : ℕ} {L δ s t : α}

structure Profile (n : ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ

def Profile.empty (n : ℕ) : Profile n := ⟨fun _ => 0, fun _ => 0⟩

def Profile.restrict (x : Profile n) (σ : Fin m → Fin n) : Profile m :=
  ⟨x.left ∘ σ,x.right ∘ σ⟩

def Profile.ordered (x : Profile n) : Prop := Antitone x.left ∧ Monotone x.right

/-- Only the combined true count is needed in this corollary. -/
structure Reports (n W : ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ
  actual : Fin n → ℕ
  decreasing : Antitone left
  increasing : Monotone right
  lower : ∀ j, actual j ≤ left j + right j
  upper : ∀ j, left j + right j ≤ actual j + W

/-- Plug in pointwise lower and upper bounds of Theorem 12. -/
def Reports.ofBounds (p q loP hiP loQ hiQ : Fin n → ℕ)
    (hp : Antitone hiP) (hq : Monotone hiQ)
    (bp : ∀ j, loP j ≤ p j ∧ p j ≤ hiP j)
    (bq : ∀ j, loQ j ≤ q j ∧ q j ≤ hiQ j)
    (width : ∀ j, (hiP j - loP j) + (hiQ j - loQ j) ≤ W) : Reports n W where
  left := hiP
  right := hiQ
  actual j := p j + q j
  decreasing := hp
  increasing := hq
  lower j := Nat.add_le_add (bp j).2 (bq j).2
  upper j := by have := bp j; have := bq j; have := width j; omega

/-- Exact terms introduced in this transition only. -/
structure Extra (α : Type) [Preorder α] [Zero α] (n : ℕ) where
  left : Fin n → α
  right : Fin n → α
  decreasing : Antitone left
  increasing : Monotone right
  nonneg_left : ∀ j, 0 ≤ left j
  nonneg_right : ∀ j, 0 ≤ right j

/-- One new grid height. -/
def pass (L δ s t : α) (old count : ℕ) (extra : α) : ℕ :=
  ⌈(δ*s*old + s/L*count + extra)/(δ*t)⌉₊

def change (L δ s t : α) (x : Profile n) (r : Reports n W) (d : Extra α n) :
    Profile n :=
  ⟨fun j => pass L δ s t (x.left j) (r.left j) (d.left j),
   fun j => pass L δ s t (x.right j) (r.right j) (d.right j)⟩

/-- Exact accounting at original units. -/
def charge (L s : α) (u : Fin n → α) (r : Reports n W) (d : Extra α n)
    (j : Fin n) : α := u j + s/L*r.actual j + d.left j + d.right j

/-- A branch described by a sequence of restrictions and changes of scale.
Take a restriction first if a scale changes on entry into a proper child. -/
inductive Branch (L δ : α) (W : ℕ) :
    {n : ℕ} → α → Profile n → (Fin n → α) → Prop
  | start {n : ℕ} {s : α} (hs : 0 < s) : Branch L δ W s (.empty n) (fun _ => 0)
  | restrict {n m : ℕ} {s : α} {x : Profile n} {u : Fin n → α}
      (h : Branch L δ W s x u) (σ : Fin m → Fin n) (hm : Monotone σ) :
      Branch L δ W s (x.restrict σ) (u ∘ σ)
  | step {n : ℕ} {s t : α} {x : Profile n} {u : Fin n → α}
      (h : Branch L δ W s x u) (ht : 2*s ≤ t) (r : Reports n W) (d : Extra α n) :
      Branch L δ W t (change L δ s t x r d) (charge L s u r d)

theorem Branch.positive {x : Profile n} {u : Fin n → α} (h : Branch L δ W s x u) :
    0 < s := by
  induction h with
  | start hs => exact hs
  | restrict _ _ _ ih => exact ih
  | step _ ht _ _ ih => exact lt_of_lt_of_le (by positivity) ht

theorem pass_mono (hl : 0 < L) (hd : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    {i j k l : ℕ} {a b : α} (hi : i ≤ j) (hk : k ≤ l) (ha : a ≤ b) :
    pass L δ s t i k a ≤ pass L δ s t j l b := by
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (by positivity))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (by positivity))) ha

theorem Branch.ordered {x : Profile n} {u : Fin n → α} (h : Branch L δ W s x u)
    (hl : 0 < L) (hd : 0 < δ) : x.ordered := by
  induction h with
  | start _ => exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | restrict _ _ hm ih => exact ⟨ih.1.comp_monotone hm,ih.2.comp hm⟩
  | step h ht r d ih =>
    have hp := h.positive
    have hu := lt_of_lt_of_le (by positivity) ht
    exact ⟨fun _ _ hij => pass_mono hl hd hp hu (ih.1 hij) (r.decreasing hij) (d.decreasing hij),
      fun _ _ hij => pass_mono hl hd hp hu (ih.2 hij) (r.increasing hij) (d.increasing hij)⟩

theorem pass_bounds (hl : 0 < L) (hd : 0 < δ) (hs : 0 < s) (ht : 0 < t)
    (i j : ℕ) {a : α} (ha : 0 ≤ a) :
    let z := δ*s*i + s/L*j + a
    z ≤ δ*t*pass L δ s t i j a ∧ δ*t*pass L δ s t i j a ≤ z + δ*t := by
  intro z
  have hw : 0 < δ*t := by positivity
  have hx : 0 ≤ z := by dsimp [z]; positivity
  have e : δ*t * (z / (δ*t)) = z := mul_div_cancel₀ _ hw.ne'
  constructor
  · rw [mul_comm (δ*t),← div_le_iff₀ hw]
    exact Nat.le_ceil _
  · have hb := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (div_nonneg hx hw.le)).le hw.le
    rw [mul_add,e,mul_one] at hb
    exact hb

omit [FloorRing α] in
theorem Reports.count_bounds (r : Reports n W) (j : Fin n) {a : α} (ha : 0 ≤ a) :
    a * r.actual j ≤ a * r.left j + a * r.right j ∧
    a * r.left j + a * r.right j ≤ a * r.actual j + a * W := by
  rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add]
  exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.lower j)) ha,
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.upper j)) ha⟩

def incoming (δ s : α) (x : Profile n) (j : Fin n) : α :=
  δ*s*x.left j + δ*s*x.right j

/-- The extra factor 4 on δ allows for two ceilings and the geometric tail.
The unused copy of W/L is reserved for the final local report. -/
theorem Branch.incoming_error {x : Profile n} {u : Fin n → α}
    (h : Branch L δ W s x u) (hl : 0 < L) (hd : 0 < δ) (j : Fin n) :
    0 ≤ incoming δ s x j - u j ∧
    incoming δ s x j - u j ≤ s * (W / L + 4*δ) := by
  induction h with
  | start hs =>
    simp only [incoming,Profile.empty,Nat.cast_zero,mul_zero,add_zero,sub_zero,le_refl,true_and]
    positivity
  | restrict _ σ _ ih => exact ih (σ j)
  | @step n s t x u h ht r d ih =>
    have hs := h.positive
    have ht' := lt_of_lt_of_le (by positivity) ht
    obtain ⟨ha,hb⟩ := pass_bounds hl hd hs ht' (x.left j) (r.left j) (d.nonneg_left j)
    obtain ⟨hc,he⟩ := pass_bounds hl hd hs ht' (x.right j) (r.right j) (d.nonneg_right j)
    obtain ⟨hf,hg⟩ := r.count_bounds j (show 0 ≤ s/L by positivity)
    obtain ⟨hx,hy⟩ := ih j
    have hz := mul_le_mul_of_nonneg_right ht (show 0 ≤ (W:α)/L + 2*δ by positivity)
    simp only [incoming,change,charge] at hx hy ⊢
    constructor
    · linarith only [ha,hc,hx,hf]
    · rw [show s/L*(W:α) = s*(W/L) by ring] at hg
      linarith only [hb,he,hy,hg,hz]

def estimate (L δ s : α) (x : Profile n) (r : Reports n W) (j : Fin n) (q : ℕ) : α :=
  incoming δ s x j + s/L*(r.left j + r.right j + q : ℕ)

def load (L s : α) (u : Fin n → α) (r : Reports n W) (j : Fin n) (q : ℕ) : α :=
  u j + s/L*(r.actual j + q : ℕ)

/-- Corollary 13. Includes the exact pending batch, also when a token
disappears on both sides of the pivot. -/
theorem Branch.pivot {x : Profile n} {u : Fin n → α}
    (h : Branch L δ W s x u) (hl : 0 < L) (hd : 0 < δ)
    (r : Reports n W) (j : Fin n) (q : ℕ) :
    let E := estimate L δ s x r j q - load L s u r j q
    0 ≤ E ∧ E ≤ 2*s*(W / L + 2*δ) := by
  have hs := h.positive
  obtain ⟨ha,hb⟩ := h.incoming_error hl hd j
  obtain ⟨hc,he⟩ := r.count_bounds j (show 0 ≤ s/L by positivity)
  simp only [estimate,load,Nat.cast_add]
  constructor
  · linarith only [ha,hc]
  · rw [show s/L*(W:α) = s*(W/L) by ring] at he
    linarith only [hb,he]

/-- Numerical specialization for the two-sided sweep of Section 10.2. -/
theorem Branch.sweep {x : Profile n} {u : Fin n → α}
    (h : Branch L (1/64 : α) W s x u) (hl : 0 < L)
    (hw : (W:α)/L ≤ 1/128) (r : Reports n W) (j : Fin n) (q : ℕ) :
    let E := estimate L (1/64) s x r j q - load L s u r j q
    0 ≤ E ∧ E ≤ 5*s/64 := by
  have hs := h.positive
  obtain ⟨ha,hb⟩ := h.pivot hl (by positivity) r j q
  exact ⟨ha,hb.trans (by linarith only [mul_le_mul_of_nonneg_left hw hs.le])⟩

end IntervalSums.AdaptiveScale
