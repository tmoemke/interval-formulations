/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowObserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local errors and replacement on the sampled tree

A tuple group may retain the ordinary tuple and all outgoing enlarged
states while forgetting how incoming slots were chosen. The gluing kernel
is constant on those groups below the tuple. Hence a conditional identity
proved with the outgoing subtrees fixed is preserved under sampling.

The replacement estimate separates this signed cancellation from the two
absolute errors at starts and at discarded slots. Local estimates are
required only *on average* over enlarged tuples above an ordinary tuple.
-/

namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Law
variable {A : Type} (L : Law A)

theorem abs_avg_le (f : A → ℝ) : |L.avg f| ≤ L.avg (fun x => |f x|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (L.nonneg i)]

theorem avg_weighted_sum {I : Type} (s : Finset I) (w : I → ℝ) (f : I → A → ℝ) :
    L.avg (fun x => ∑ i ∈ s, w i * f i x) = ∑ i ∈ s, w i * L.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Law

namespace Tree
variable {A B : Type}

def join (t : A) : Branch (Tree A) → Tree A
  | .leaf => .leaf t
  | .unary x => .unary t x
  | .split x y => .split t x y

def childSum (Z : Tree A → ℝ) : Tree A → ℝ
  | .leaf _ => 0
  | .unary _ x => Z x
  | .split _ x y => Z x + Z y

theorem accumulate_sub (f g : Tree A → ℝ) :
    accumulate (fun x => f x - g x) = fun x => x.accumulate f - x.accumulate g := by
  funext x
  induction x <;> simp only [accumulate, *] <;> ring

theorem accumulate_add (f g : Tree A → ℝ) :
    accumulate (fun x => f x + g x) = fun x => x.accumulate f + x.accumulate g := by
  funext x
  induction x <;> simp only [accumulate, *] <;> ring

theorem accumulate_map (p : A → B) (f : Tree B → ℝ) :
    accumulate (fun x => f (x.map p)) = fun x => (x.map p).accumulate f := by
  funext x
  induction x <;> simp only [accumulate, map, *]

theorem accumulate_telescope (Z : Tree A → ℝ) :
    accumulate (fun x => Z x - x.childSum Z) = Z := by
  funext x
  induction x <;> simp only [accumulate, *] <;> simp only [childSum, sub_zero, sub_add_cancel]

end Tree

def Branch.law {S T : Type} (K : S → Law (Tree T)) : Branch S → Law (Branch (Tree T))
  | .leaf => .pure .leaf
  | .unary s => (K s).map .unary
  | .split s r => (K s).pair (K r) .split

namespace System
variable {S T B : Type} {H : System S T}

theorem graft_eq (H : System S T) (t : T) (K : S → Law (Tree T)) :
    H.graft t K = ((H.kids t).law K).map (Tree.join t) := by
  rw [graft]
  cases H.kids t <;> rfl

/-- Tuples with the same key retain the same outgoing states.
No agreement on the incoming enlarged state is required. -/
structure Grouping (H : System S T) (B : Type) where
  key : T → B
  states : B → Branch S
  agree : ∀ t, H.kids t = states (key t)

variable [Fintype T] [DecidableEq B] {a : T → ℝ}

/-- The weighted signed discrepancy vanishes within each group for
every legal fixed continuation below a tuple of positive mass. -/
def Grouping.Centered (q : Grouping H B) (a : T → ℝ) (X : Tree T → ℝ) : Prop :=
  ∀ t, 0 < a t → ∀ d, H.Valid (H.src t) (Tree.join t d) →
    ∑ u with q.key u = q.key t, a u * X (Tree.join u d) = 0

variable [Fintype S] [DecidableEq S] {ρ : S → ℝ}

theorem Grouping.row_zero (q : Grouping H B) (h : H.Feasible ρ a)
    {X : Tree T → ℝ} (hc : q.Centered a X) (b : B) :
    ∑ t with q.key t = b, a t * (H.graft t h.kernel).avg X = 0 := by
  let L := (q.states b).law h.kernel
  let row := univ.filter (fun t => q.key t = b)
  let F := fun t d => X (Tree.join t d)
  have he : ∀ t ∈ row, (H.graft t h.kernel).avg X = L.avg (F t) := by
    intro t ht
    rw [graft_eq, q.agree, (mem_filter.mp ht).2]
    rfl
  refine Eq.trans (sum_congr rfl fun i hi => congrArg (a i * ·) (he i hi)) ?_
  rw [← Law.avg_weighted_sum]
  refine Eq.trans (L.avg_congr (g := fun _ => 0) ?_) (by simp [Law.avg])
  intro i hi
  by_cases hp : ∃ t ∈ row, 0 < a t
  · obtain ⟨t, ht, ht'⟩ := hp
    have hg := graft_support (G := H) (K := h.kernel) (t := t)
      fun s hs => (h.kernel_spec s (h.child_pos ht' hs)).2
    rw [graft_eq, q.agree, (mem_filter.mp ht).2] at hg
    have hz := hc t ht' (L.draw i) (hg i hi)
    rwa [(mem_filter.mp ht).2] at hz
  · refine sum_eq_zero fun t ht => ?_
    have ht' : a t = 0 := le_antisymm (le_of_not_gt fun h' => hp ⟨t, ht, h'⟩) (h.nonneg t)
    rw [ht', zero_mul]

theorem Grouping.cancellation [Fintype B] (q : Grouping H B) (h : H.Feasible ρ a)
    {X : Tree T → ℝ} (hc : q.Centered a X) :
    h.law.avg (Tree.accumulate X) = 0 := by
  rw [h.avg_accumulate, ← Finset.sum_fiberwise univ q.key]
  exact sum_eq_zero fun b _ => q.row_zero h hc b

variable {U V : Type} {G : System U V} [Fintype V] [DecidableEq V]

/-- An estimate at an ordinary tuple. The enlarged input, the outgoing
states and the eventual continuations can all be correlated. -/
def LocalBound (p : Projection H G) (h : H.Feasible ρ a)
    (X : Tree T → ℝ) (cost : V → ℝ) : Prop :=
  ∀ v, ∑ t with p.tuple t = v, a t * (H.graft t h.kernel).avg (fun x => |X x|) ≤
    push p.tuple a v * cost v

omit [DecidableEq B] in
theorem LocalBound.global {p : Projection H G} {h : H.Feasible ρ a}
    {X : Tree T → ℝ} {cost : V → ℝ} (hb : LocalBound p h X cost) :
    |h.law.avg (Tree.accumulate X)| ≤ ∑ v, push p.tuple a v * cost v := by
  rw [h.avg_accumulate]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← Finset.sum_fiberwise univ p.tuple]
  apply sum_le_sum
  intro v _
  refine le_trans (sum_le_sum fun t _ => ?_) (hb v)
  rw [abs_mul, abs_of_nonneg (h.nonneg t)]
  exact mul_le_mul_of_nonneg_left (Law.abs_avg_le _ _) (h.nonneg t)

/-- Quantities for a computation, extended by zero off its active nodes.
At a start the current empirical value is not incoming. At a terminal
node the empirical value is paid out by the terminal score. -/
structure Computation (T V : Type) where
  terminal : T → ℝ
  intended : Tree V → ℝ
  empirical : Tree T → ℝ
  incoming : Tree T → ℝ
  copied : Tree T → ℝ

namespace Computation
variable (c : Computation T V) (p : Projection H G)

def startError (x : Tree T) := c.empirical x - c.incoming x - c.intended (x.map p.tuple)

def discardError (x : Tree T) := c.terminal x.top + c.copied x - c.empirical x

def copyError (x : Tree T) := x.childSum c.incoming - c.copied x

omit [Fintype T] [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V] in
/-- Exact telescope before taking expectations. -/
theorem telescope (x : Tree T) :
    x.total c.terminal - (x.map p.tuple).accumulate c.intended =
      x.accumulate (c.startError p) + x.accumulate c.discardError +
        x.accumulate c.copyError + c.incoming x := by
  have he : (fun y : Tree T => c.terminal y.top - c.intended (y.map p.tuple)) =
      (fun y => c.startError p y + c.discardError y + c.copyError y +
        (c.incoming y - y.childSum c.incoming)) := by
    funext y
    unfold startError discardError copyError
    ring
  have ht := congrFun (congrArg Tree.accumulate he) x
  rw [Tree.accumulate_sub, Tree.accumulate_top, Tree.accumulate_map,
    Tree.accumulate_add, Tree.accumulate_add, Tree.accumulate_add, Tree.accumulate_telescope] at ht
  exact ht

variable [Fintype B] (q : Grouping H B) (h : H.Feasible ρ a)

/-- The signed identity is needed with child subtrees fixed. The two
absolute estimates need only hold after averaging over each ordinary tuple. -/
structure Estimates (p : Projection H G) (q : Grouping H B) (h : H.Feasible ρ a)
    (c : Computation T V) (start discard : V → ℝ) : Prop where
  no_input : ∀ x, H.Accepted x → c.incoming x = 0
  centered : q.Centered a c.copyError
  starts : LocalBound p h (c.startError p) start
  discards : LocalBound p h c.discardError discard

theorem bound {start discard : V → ℝ} (he : Estimates p q h c start discard) :
    |(∑ t, a t * c.terminal t) -
      (h.law.map (Tree.map p.tuple)).avg (Tree.accumulate c.intended)| ≤
        ∑ v, push p.tuple a v * (start v + discard v) := by
  have hi : h.law.avg c.incoming = 0 :=
    (h.law.avg_congr (g := fun _ => 0)
      fun i hp => he.no_input _ (h.supports i hp)).trans (h.law.avg_const h.normal _)
  rw [← h.avg_total, Law.map_avg, ← Law.avg_sub,
    show (fun x : Tree T => x.total c.terminal - (x.map p.tuple).accumulate c.intended) = _ from
      funext (c.telescope p),
    Law.avg_add, Law.avg_add, Law.avg_add, hi, q.cancellation h he.centered, add_zero, add_zero]
  simp only [mul_add, sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add he.starts.global he.discards.global)

end Computation

/-- One ordinary law handles all the computations simultaneously, even
with multiple possible parents or an unknown starting root below a merge. -/
theorem replacement [Fintype B] [Fintype U] [DecidableEq U] {I : Type} [Fintype I]
    (p : Projection H G) (q : Grouping H B) (h : H.Feasible ρ a)
    (c : I → Computation T V) (start discard : I → V → ℝ)
    (he : ∀ i, Computation.Estimates p q h (c i) (start i) (discard i)) :
    ∃ L, G.Realizes L (push p.state ρ) (push p.tuple a) ∧
      ∑ i, |(∑ t, a t * (c i).terminal t) - L.avg (Tree.accumulate (c i).intended)| ≤
        L.avg (Tree.total (fun v => ∑ i, (start i v + discard i v))) := by
  have hr := h.realizes.project p
  refine ⟨_, hr, ?_⟩
  rw [hr.tuples]
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_le_sum fun i _ => (c i).bound p q h (he i)

end System
end
end IntervalSums.Flow
