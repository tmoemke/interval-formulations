/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transition masses and distributions on trees

The linear system has one nonnegative mass for each tuple and one for
each allowed root. A state may be reached through different parents.
We count incoming occurrences with multiplicity, even when both children
of a tuple are the same state.

The main construction builds an actual finite sampler. Its law realizes
all tuple masses at once. The proof tests against arbitrary additive
outputs and cancels all contributions below the roots by flow balance.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

/-- A finite nonnegative measure with an explicit finite sample space.
We allow total mass zero for conditionals at inaccessible states. -/
structure Law (α : Type*) where
  Ω : Type
  finite : Fintype Ω
  weight : Ω → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  draw : Ω → α

attribute [instance] Law.finite

namespace Law
variable {α : Type*} {β : Type*} {γ : Type*} (L : Law α)

def avg (f : α → ℝ) : ℝ := ∑ i, L.weight i * f (L.draw i)

def Normal : Prop := L.avg (fun _ => 1) = 1

def Supports (P : α → Prop) : Prop := ∀ i, 0 < L.weight i → P (L.draw i)

theorem avg_mono {f g : α → ℝ} (h : ∀ i, 0 < L.weight i → f (L.draw i) ≤ g (L.draw i)) :
    L.avg f ≤ L.avg g := by
  refine sum_le_sum fun i _ => ?_
  rcases (L.nonneg i).eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

theorem avg_congr {f g : α → ℝ} (h : ∀ i, 0 < L.weight i → f (L.draw i) = g (L.draw i)) :
    L.avg f = L.avg g :=
  le_antisymm (L.avg_mono fun i hp => (h i hp).le) (L.avg_mono fun i hp => (h i hp).ge)

theorem avg_nonneg {f : α → ℝ} (h : ∀ i, 0 < L.weight i → 0 ≤ f (L.draw i)) :
    0 ≤ L.avg f := by
  simpa [avg] using L.avg_mono (f := fun _ => 0) h

theorem avg_add (f g : α → ℝ) :
    L.avg (fun a => f a + g a) = L.avg f + L.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    L.avg (fun a => f a - g a) = L.avg f - L.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_const (h : L.Normal) (b : ℝ) : L.avg (fun _ => b) = b := by
  simp only [Normal, avg, mul_one] at h
  rw [avg, ← sum_mul, h, one_mul]

theorem avg_sum {ι : Type} [Fintype ι] (f : ι → α → ℝ) :
    L.avg (fun a => ∑ i, f i a) = ∑ i, L.avg (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

def empty (α : Type*) : Law α :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => le_rfl, Empty.elim⟩

def pure (x : α) : Law α := ⟨Unit, inferInstance, fun _ => 1, fun _ => zero_le_one, fun _ => x⟩

@[simp] theorem pure_avg (x : α) (f : α → ℝ) : (pure x).avg f = f x := by simp [avg, pure]

def map (g : α → β) : Law β :=
  ⟨L.Ω, L.finite, L.weight, L.nonneg, fun i => g (L.draw i)⟩

@[simp] theorem map_avg (g : α → β) (f : β → ℝ) :
    (L.map g).avg f = L.avg (fun x => f (g x)) := rfl

def pair (R : Law β) (g : α → β → γ) : Law γ :=
  ⟨L.Ω × R.Ω, inferInstance, fun i => L.weight i.1 * R.weight i.2,
    fun _ => mul_nonneg (L.nonneg _) (R.nonneg _), fun i => g (L.draw i.1) (R.draw i.2)⟩

@[simp] theorem pair_avg (R : Law β) (g : α → β → γ) (f : γ → ℝ) :
    (L.pair R g).avg f = L.avg (fun x => R.avg (fun y => f (g x y))) := by
  simp only [avg, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem pair_support (R : Law β) {P : α → Prop} {Q : β → Prop}
    (hL : L.Supports P) (hR : R.Supports Q) (g : α → β → γ) {U : γ → Prop}
    (h : ∀ x y, P x → Q y → U (g x y)) : (L.pair R g).Supports U := by
  intro i hi
  exact h _ _ (hL _ (pos_of_mul_pos_left hi (R.nonneg i.2)))
    (hR _ (pos_of_mul_pos_right hi (L.nonneg i.1)))

variable {ι : Type} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (K : ι → Law α)

def mix : Law α :=
  ⟨Σ i, (K i).Ω, inferInstance, fun z => w z.1 * (K z.1).weight z.2,
    fun _ => mul_nonneg (hw _) ((K _).nonneg _), fun z => (K z.1).draw z.2⟩

@[simp] theorem mix_avg (f : α → ℝ) :
    (mix w hw K).avg f = ∑ i, w i * (K i).avg f := by
  simp only [mix, avg, Fintype.sum_sigma, mul_sum, mul_assoc]

theorem mix_normal (hs : ∑ i, w i = 1)
    (h : ∀ i, 0 < w i → (K i).Normal) : (mix w hw K).Normal := by
  rw [Normal, mix_avg]
  refine Eq.trans ?_ hs
  apply sum_congr rfl
  intro i _
  rcases (hw i).eq_or_lt with he | hp
  · rw [← he, zero_mul]
  · rw [show (K i).avg (fun _ => 1) = 1 from h _ hp, mul_one]

theorem mix_support {P : α → Prop}
    (h : ∀ i, 0 < w i → (K i).Supports P) : (mix w hw K).Supports P := by
  intro z hz
  exact h z.1 (pos_of_mul_pos_left hz ((K z.1).nonneg z.2)) z.2
    (pos_of_mul_pos_right hz (hw z.1))

end Law

inductive Branch (S : Type) where
  | leaf
  | unary (x : S)
  | split (x y : S)

namespace Branch

variable {S : Type}

def sum (b : Branch S) (f : S → ℝ) : ℝ := match b with
  | .leaf => 0
  | .unary x => f x
  | .split x y => f x + f y

def Has (b : Branch S) (s : S) : Prop := match b with
  | .leaf => False
  | .unary x => x = s
  | .split x y => x = s ∨ y = s

def multiplicity [DecidableEq S] (b : Branch S) (s : S) : ℝ :=
  b.sum (fun x => if x = s then 1 else 0)

variable [DecidableEq S]

theorem multiplicity_nonneg (b : Branch S) (s : S) : 0 ≤ b.multiplicity s := by
  cases b <;> simp only [multiplicity, sum] <;> (try split_ifs) <;> norm_num

theorem multiplicity_pos {b : Branch S} {s : S} (h : b.Has s) :
    0 < b.multiplicity s := by
  cases b <;> simp only [Has, multiplicity, sum] at *
  · simp [h]
  · rcases h with rfl | rfl <;> split_ifs <;> norm_num <;> contradiction

theorem reconstruct [Fintype S] (b : Branch S) (g : S → ℝ) :
    ∑ s, b.multiplicity s * g s = b.sum g := by
  cases b <;> simp [multiplicity, sum, ite_mul, add_mul, sum_add_distrib]

end Branch

inductive Tree (T : Type) where
  | leaf (t : T)
  | unary (t : T) (x : Tree T)
  | split (t : T) (x y : Tree T)

namespace Tree
variable {T : Type}
def top : Tree T → T
  | .leaf t | .unary t _ | .split t _ _ => t

def total (f : T → ℝ) : Tree T → ℝ
  | .leaf t => f t
  | .unary t x => f t + x.total f
  | .split t x y => f t + (x.total f + y.total f)

theorem total_nonneg (x : Tree T) {f : T → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ x.total f := by
  induction x with
  | leaf t => exact hf t
  | unary t _ ih => exact add_nonneg (hf t) ih
  | split t _ _ ih ih' => exact add_nonneg (hf t) (add_nonneg ih ih')

def count [DecidableEq T] (x : Tree T) (t : T) : ℝ :=
  x.total (fun u => if u = t then 1 else 0)

theorem reconstruct [DecidableEq T] [Fintype T] (x : Tree T) (f : T → ℝ) :
    ∑ t, x.count t * f t = x.total f := by
  induction x <;> simp_all [count, total, add_mul, ite_mul, sum_add_distrib]

end Tree

structure System (S T : Type) where
  src : T → S
  kids : T → Branch S
  root : S → Prop
  height : S → ℕ
  down : ∀ t s, (kids t).Has s → height s < height (src t)

namespace System
variable {S T : Type} (G : System S T)

/-- A derivation with its initial state given explicitly. -/
inductive Valid : S → Tree T → Prop
  | leaf (t : T) (h : G.kids t = .leaf) : Valid (G.src t) (.leaf t)
  | unary (t : T) {s : S} (h : G.kids t = .unary s) {x : Tree T}
      (hx : Valid s x) : Valid (G.src t) (.unary t x)
  | split (t : T) {s r : S} (h : G.kids t = .split s r) {x y : Tree T}
      (hx : Valid s x) (hy : Valid r y) : Valid (G.src t) (.split t x y)

def Accepted (x : Tree T) : Prop := G.root (G.src x.top) ∧ G.Valid (G.src x.top) x

theorem Valid.top {G : System S T} {s : S} {x : Tree T} (h : G.Valid s x) :
    G.src x.top = s := by cases h <;> rfl

theorem Valid.telescopes {G : System S T} {s : S} {x : Tree T} (h : G.Valid s x) (g : S → ℝ) :
    x.total (fun t => g (G.src t) - (G.kids t).sum g) = g s := by
  induction h with
  | leaf t h => simp [Tree.total, h, Branch.sum]
  | unary t h _ ih => rw [Tree.total, ih, h, Branch.sum, sub_add_cancel]
  | split t h _ _ ih ih' => rw [Tree.total, ih, ih', h, Branch.sum, sub_add_cancel]

variable [DecidableEq S] [Fintype T]

def mass (a : T → ℝ) (s : S) : ℝ := ∑ t : { t // G.src t = s }, a t.val

structure Feasible [Fintype S] (ρ : S → ℝ) (a : T → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ a t
  root_nonneg : ∀ s, 0 ≤ ρ s
  root_support : ∀ s, 0 < ρ s → G.root s
  root_total : ∑ s, ρ s = 1
  balance : ∀ s, G.mass a s = ρ s + ∑ t, a t * (G.kids t).multiplicity s

variable [Fintype S] {ρ : S → ℝ} {a : T → ℝ}

theorem mass_test (a : T → ℝ) (g : S → ℝ) :
    ∑ s, G.mass a s * g s = ∑ t, a t * g (G.src t) := by
  rw [← Fintype.sum_fiberwise G.src (fun t => a t * g (G.src t))]
  refine sum_congr rfl fun s _ => ?_
  rw [mass, sum_mul]
  exact sum_congr rfl fun t _ => by rw [t.property]

variable {G}

theorem Feasible.test (ha : G.Feasible ρ a) (g : S → ℝ) :
    ∑ s, G.mass a s * g s = ∑ s, ρ s * g s + ∑ t, a t * (G.kids t).sum g := by
  simp only [ha.balance, add_mul, sum_add_distrib, sum_mul, mul_assoc]
  congr 1
  rw [sum_comm]
  simp only [← mul_sum, Branch.reconstruct]

theorem Feasible.telescope (ha : G.Feasible ρ a) (g : S → ℝ) :
    ∑ t, a t * (g (G.src t) - (G.kids t).sum g) = ∑ s, ρ s * g s := by
  simp only [mul_sub, sum_sub_distrib, ← G.mass_test, ha.test, add_sub_cancel_right]

theorem feasible_of_test (ha : ∀ t, 0 ≤ a t) (hρ : ∀ s, 0 ≤ ρ s)
    (hs : ∀ s, 0 < ρ s → G.root s) (h1 : ∑ s, ρ s = 1)
    (h : ∀ g, ∑ t, a t * (g (G.src t) - (G.kids t).sum g) = ∑ s, ρ s * g s) :
    G.Feasible ρ a := by
  refine ⟨ha, hρ, hs, h1, fun s => ?_⟩
  have hh (g : S → ℝ) := h g
  simp only [mul_sub, sum_sub_distrib, ← G.mass_test] at hh
  have ht := hh (fun y => if y = s then 1 else 0)
  rw [sub_eq_iff_eq_add] at ht
  simpa [mul_ite, Branch.multiplicity] using ht

end System
end
end IntervalSums.Flow
