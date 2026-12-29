/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Flow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Gluing the conditional laws

The expected number of uses of a tuple is its prescribed mass.
More generally, an observable on a whole visited subtree can be evaluated
by first charging that mass and then sampling the subtrees of that tuple
independently from the laws at its children. The latter identity is useful
when continuations are revealed only after choosing the current tuple.
-/

namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Tree
variable {T : Type}

/-- Sum an observable over all rooted subtrees, including the tree itself. -/
def accumulate (H : Tree T → ℝ) : Tree T → ℝ
  | .leaf t => H (.leaf t)
  | .unary t x => H (.unary t x) + x.accumulate H
  | .split t x y => H (.split t x y) + (x.accumulate H + y.accumulate H)

theorem accumulate_top (f : T → ℝ) : accumulate (fun x => f x.top) = total f := by
  funext x
  induction x <;> simp_all [accumulate, top, total]

end Tree

namespace System

variable {S T : Type} (G : System S T)

def graft (t : T) (K : S → Law (Tree T)) : Law (Tree T) := match G.kids t with
  | .leaf => .pure (.leaf t)
  | .unary s => (K s).map (.unary t)
  | .split s r => (K s).pair (K r) (.split t)

variable {G} {K K' : S → Law (Tree T)} {t : T}

theorem graft_congr (h : ∀ s, (G.kids t).Has s → K s = K' s) :
    G.graft t K = G.graft t K' := by
  unfold graft
  cases he : G.kids t with
  | leaf => rfl
  | unary s => simp only [h s (by rw [he]; exact rfl)]
  | split s r => simp only [h s (by rw [he]; exact Or.inl rfl), h r (by rw [he]; exact Or.inr rfl)]

theorem graft_normal (h : ∀ s, (G.kids t).Has s → (K s).Normal) :
    (G.graft t K).Normal := by
  rw [Law.Normal, graft]
  cases he : G.kids t with
  | leaf => simp
  | unary s =>
    rw [Law.map_avg]
    exact h s (by rw [he]; exact rfl)
  | split s r =>
    rw [Law.pair_avg, (K r).avg_const (h r (by rw [he]; exact Or.inr rfl))]
    exact h s (by rw [he]; exact Or.inl rfl)

theorem graft_support (h : ∀ s, (G.kids t).Has s → (K s).Supports (G.Valid s)) :
    (G.graft t K).Supports (G.Valid (G.src t)) := by
  rw [graft]
  cases he : G.kids t with
  | leaf => exact fun _ _ => .leaf t he
  | unary s => exact fun i hi => .unary t he (h s (by rw [he]; exact rfl) i hi)
  | split s r =>
    exact (K s).pair_support (K r) (h s (by rw [he]; exact Or.inl rfl))
      (h r (by rw [he]; exact Or.inr rfl)) _ fun _ _ => .split t he

theorem graft_top (G : System S T) (K : S → Law (Tree T)) (t : T) :
    (G.graft t K).Supports (fun x => x.top = t) := by
  rw [graft]
  cases G.kids t <;> exact fun _ _ => rfl

theorem graft_accumulate (h : ∀ s, (G.kids t).Has s → (K s).Normal) (H : Tree T → ℝ) :
    (G.graft t K).avg (Tree.accumulate H) = (G.graft t K).avg H +
      (G.kids t).sum (fun s => (K s).avg (Tree.accumulate H)) := by
  unfold graft
  cases he : G.kids t with
  | leaf => simp [Tree.accumulate, Branch.sum]
  | unary s => simp only [Branch.sum, Law.map_avg, Tree.accumulate, Law.avg_add]
  | split s r =>
    have hs := h s (by rw [he]; exact Or.inl rfl)
    have hr := h r (by rw [he]; exact Or.inr rfl)
    simp only [Branch.sum, Law.pair_avg, Tree.accumulate, Law.avg_add,
      (K r).avg_const hr, (K s).avg_const hs]

variable [DecidableEq S] [Fintype S] [Fintype T] {ρ : S → ℝ} {a : T → ℝ}

namespace Feasible
variable (h : G.Feasible ρ a)
include h

theorem mass_nonneg (s : S) : 0 ≤ G.mass a s := sum_nonneg fun _ _ => h.nonneg _

theorem mass_ge_root (s : S) : ρ s ≤ G.mass a s := by
  rw [h.balance]
  exact le_add_of_nonneg_right (sum_nonneg fun t _ => mul_nonneg (h.nonneg t)
    ((G.kids t).multiplicity_nonneg s))

theorem mass_ge {s : S} {t : T} (ht : G.src t = s) : a t ≤ G.mass a s :=
  single_le_sum (f := fun u : {u // G.src u = s} => a u.val) (fun _ _ => h.nonneg _)
    (mem_univ ⟨t, ht⟩)

theorem child_pos {s : S} {t : T} (ht : 0 < a t) (hx : (G.kids t).Has s) :
    0 < G.mass a s := by
  rw [h.balance]
  exact add_pos_of_nonneg_of_pos (h.root_nonneg s)
    ((mul_pos ht (Branch.multiplicity_pos hx)).trans_le
      (single_le_sum (f := fun u => a u * (G.kids u).multiplicity s)
        (fun u _ => mul_nonneg (h.nonneg u) ((G.kids u).multiplicity_nonneg s)) (mem_univ t)))

/-- Zero-mass states need no arbitrary legal completion. They get a zero law. -/
def step (h : G.Feasible ρ a) (K : S → Law (Tree T)) (s : S) : Law (Tree T) :=
  Law.mix (fun t : { t // G.src t = s } => a t.val / G.mass a s)
    (fun t => div_nonneg (h.nonneg t.val) (h.mass_nonneg s)) (fun t => G.graft t.val K)

theorem step_congr (s : S) (he : ∀ x, G.height x < G.height s → K x = K' x) :
    h.step K s = h.step K' s := by
  unfold step
  congr 1
  funext t
  apply graft_congr
  intro x hx
  exact he x (by simpa only [t.property] using G.down t.val x hx)

def iter (h : G.Feasible ρ a) : ℕ → S → Law (Tree T)
  | 0 => fun _ => .empty _
  | n+1 => h.step (iter h n)

theorem iter_stable (n : ℕ) (s : S) (hs : G.height s < n) :
    h.iter (n+1) s = h.iter n s := by
  induction n generalizing s with
  | zero => exact (Nat.not_lt_zero _ hs).elim
  | succ n ih =>
    change h.step (h.step (h.iter n)) s = h.step (h.iter n) s
    apply step_congr
    exact fun x hx => ih x (lt_of_lt_of_le hx (Nat.le_of_lt_succ hs))

def kernel (h : G.Feasible ρ a) := h.iter ((∑ s, G.height s) + 1)

theorem kernel_eq (s : S) : h.kernel s = h.step h.kernel s := by
  unfold kernel
  exact (h.iter_stable _ s (Nat.lt_succ_of_le
    (single_le_sum (f := G.height) (fun _ _ => Nat.zero_le _) (mem_univ s)))).symm

theorem kernel_spec (s : S) (hs : 0 < G.mass a s) :
    (h.kernel s).Normal ∧ (h.kernel s).Supports (G.Valid s) := by
  suffices hh : ∀ n : ℕ, ∀ s, G.height s < n → 0 < G.mass a s →
      (h.kernel s).Normal ∧ (h.kernel s).Supports (G.Valid s) from
    hh _ _ (Nat.lt_succ_self _) hs
  intro n
  induction n with
  | zero => exact fun _ hx => (Nat.not_lt_zero _ hx).elim
  | succ n ih =>
    intro x hx hm
    have child (t : {t // G.src t = x}) (hp : 0 < a t.val / G.mass a x)
        (y : S) (hy : (G.kids t.val).Has y) :
        (h.kernel y).Normal ∧ (h.kernel y).Supports (G.Valid y) := by
      have hyx := G.down t.val y hy
      rw [t.property] at hyx
      rw [lt_div_iff₀ hm, zero_mul] at hp
      exact ih y (hyx.trans_le (Nat.le_of_lt_succ hx)) (h.child_pos hp hy)
    rw [h.kernel_eq x, step]
    constructor
    · apply Law.mix_normal
      · simp only [div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hm.ne'
      · exact fun t hp => graft_normal fun y hy => (child t hp y hy).1
    · apply Law.mix_support
      intro t hp
      have hh := graft_support (G := G) (K := h.kernel) (t := t.val)
        (fun y hy => (child t hp y hy).2)
      rwa [t.property] at hh

theorem kernel_accumulate (s : S) (H : Tree T → ℝ) :
    G.mass a s * (h.kernel s).avg (Tree.accumulate H) =
      ∑ t : { t // G.src t = s }, a t.val * ((G.graft t.val h.kernel).avg H +
        (G.kids t.val).sum (fun x => (h.kernel x).avg (Tree.accumulate H))) := by
  conv_lhs => rw [h.kernel_eq s, step, Law.mix_avg, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rcases (h.nonneg t.val).eq_or_lt with he | hp
  · simp [← he]
  · have hm := hp.trans_le (h.mass_ge t.property)
    rw [graft_accumulate (fun y hy => (h.kernel_spec y (h.child_pos hp hy)).1),
      ← mul_assoc, mul_div_cancel₀ _ hm.ne']

/-- Sample the root state first and then sample recursively by the conditional kernels. -/
def law (h : G.Feasible ρ a) : Law (Tree T) := Law.mix ρ h.root_nonneg h.kernel

theorem normal : h.law.Normal :=
  Law.mix_normal ρ h.root_nonneg h.kernel h.root_total
    fun s hp => (h.kernel_spec s (hp.trans_le (h.mass_ge_root s))).1

theorem supports : h.law.Supports G.Accepted := by
  apply Law.mix_support
  intro s hp i hi
  have hh := (h.kernel_spec s (hp.trans_le (h.mass_ge_root s))).2 i hi
  rw [Accepted, hh.top]
  exact ⟨h.root_support s hp, hh⟩

theorem root_avg (g : S → ℝ) :
    h.law.avg (fun x => g (G.src x.top)) = ∑ s, ρ s * g s := by
  rw [law, Law.mix_avg]
  refine sum_congr rfl fun s _ => ?_
  rcases (h.root_nonneg s).eq_or_lt with he | hp
  · simp [← he]
  · have hh := h.kernel_spec s (hp.trans_le (h.mass_ge_root s))
    congr 1
    exact ((h.kernel s).avg_congr (g := fun _ => g s)
      fun i hi => congrArg g (hh.2 i hi).top).trans ((h.kernel s).avg_const hh.1 _)

/-- Test *all* subtree observables. This determines expected occurrence counts,
including for states shared by multiple possible parents. -/
theorem avg_accumulate (H : Tree T → ℝ) :
    h.law.avg (Tree.accumulate H) = ∑ t, a t * (G.graft t h.kernel).avg H := by
  let E := fun s => (h.kernel s).avg (Tree.accumulate H)
  have he := (h.test E).symm
  have hs : ∑ s, G.mass a s * E s = ∑ t, a t *
      ((G.graft t h.kernel).avg H + (G.kids t).sum E) := by
    refine Eq.trans ?_ (Fintype.sum_fiberwise G.src
      (fun t => a t * ((G.graft t h.kernel).avg H + (G.kids t).sum E)))
    exact sum_congr rfl fun s _ => h.kernel_accumulate s H
  rw [hs] at he
  simp only [mul_add, sum_add_distrib] at he
  rw [law, Law.mix_avg]
  exact add_right_cancel he

theorem avg_total (f : T → ℝ) :
    h.law.avg (Tree.total f) = ∑ t, a t * f t := by
  rw [← Tree.accumulate_top, h.avg_accumulate]
  refine sum_congr rfl fun t _ => ?_
  rcases (h.nonneg t).eq_or_lt with he | hp
  · simp [← he]
  · have hn := graft_normal (G := G) (K := h.kernel) (t := t)
      fun s hs => (h.kernel_spec s (h.child_pos hp hs)).1
    congr 1
    exact ((G.graft t h.kernel).avg_congr (g := fun _ => f t)
      fun i hi => congrArg f (G.graft_top h.kernel t i hi)).trans
        ((G.graft t h.kernel).avg_const hn _)

end Feasible

/-- The masses are simultaneous moments of a single law on accepted trees. -/
structure Realizes (G : System S T) (L : Law (Tree T)) (ρ : S → ℝ) (a : T → ℝ) : Prop where
  normal : L.Normal
  supports : L.Supports G.Accepted
  roots : ∀ g : S → ℝ, L.avg (fun x => g (G.src x.top)) = ∑ s, ρ s * g s
  tuples : ∀ f, L.avg (Tree.total f) = ∑ t, a t * f t

theorem Feasible.realizes (h : G.Feasible ρ a) : G.Realizes h.law ρ a :=
  ⟨h.normal, h.supports, h.root_avg, h.avg_total⟩

namespace Realizes
variable {L : Law (Tree T)} (h : G.Realizes L ρ a)

include h

theorem root_mass (s : S) :
    L.avg (fun x => if G.src x.top = s then 1 else 0) = ρ s := by
  simpa [mul_ite] using h.roots (fun r => if r = s then 1 else 0)

omit [DecidableEq S] in
theorem tuple_mass [DecidableEq T] (t : T) : L.avg (fun x => x.count t) = a t := by
  simpa [Tree.count, mul_ite] using h.tuples (fun u => if u = t then 1 else 0)

theorem feasible : G.Feasible ρ a := by
  classical
  apply feasible_of_test
  · intro t
    rw [← h.tuple_mass t]
    exact L.avg_nonneg fun i _ => (L.draw i).total_nonneg (fun _ => by split <;> simp)
  · intro s
    rw [← h.root_mass s]
    exact L.avg_nonneg fun _ _ => by split <;> simp
  · intro s hs
    by_contra hn
    have hh : ρ s = 0 := by
      rw [← h.root_mass s]
      refine Eq.trans (L.avg_congr (g := fun _ => 0) ?_) (L.avg_const h.normal 0)
      intro i hi
      exact if_neg (fun e : G.src (L.draw i).top = s => hn (e ▸ (h.supports i hi).1))
    exact hs.ne' hh
  · simpa only [mul_one] using (h.roots (fun _ => 1)).symm.trans h.normal
  · intro g
    rw [← h.tuples, ← h.roots]
    exact L.avg_congr fun i hi => (h.supports i hi).2.telescopes g

end Realizes

/-- Exact finite convex combination characterization of the flow equations. -/
theorem feasible_iff_realizes : G.Feasible ρ a ↔ ∃ L, G.Realizes L ρ a :=
  ⟨fun h => ⟨h.law, h.realizes⟩, fun ⟨_, h⟩ => h.feasible⟩

/-- Every distribution of legal derivations induces feasible masses, including
distributions that correlate two subtrees of a tuple. -/
theorem realizes_counts [DecidableEq T] {L : Law (Tree T)}
    (hn : L.Normal) (hs : L.Supports G.Accepted) :
    G.Realizes L (fun s => L.avg (fun x => if G.src x.top = s then 1 else 0))
      (fun t => L.avg (fun x => x.count t)) := by
  refine ⟨hn, hs, ?_, ?_⟩
  · intro g
    simp only [Law.avg, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset S))]
    simp [ite_mul]
  · intro f
    simp only [Law.avg, sum_mul, mul_assoc]
    rw [sum_comm (s := (univ : Finset T))]
    simp only [← mul_sum, Tree.reconstruct]

end System
end
end IntervalSums.Flow
