/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Decorated
public import IntervalSums.TestTransport
public import IntervalSums.TerminalLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport of a fixed address down the target block

The target cut belongs to precisely one of the two inclusive child
intervals. A missing child leaves the entire interval on the other
side. Level-zero continuations have no tag, so the first visit to a
physical leaf is its last visit for this computation.

Only positive-mass tuples need to have nonempty child intervals. We
derive this fact from the ordinary flow, without imposing any extra
local constraints on the grammar.
-/
namespace IntervalSums.Comparison.Pivot.Band.TargetRoute
open Classical Finset Flow Decorated
noncomputable section

variable {B : Type} {W : Rules B} {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (c : Fin (n+1)) (h e : ℕ)

/-- Membership of the physical cut at a tagged vertex. -/
def contains (s : Decorated.State n H D S B) : Prop :=
  s.2.isSome ∧ s.1.lo.val ≤ c.val ∧ c.val ≤ s.1.hi.val

def visit (s : Decorated.State n H D S B) : Prop :=
  contains c s ∧ s.1.level.val = h

/-- Incoming edges after the start, including the edge into the final
level. When the start is already terminal the set is empty. -/
def active (s : Decorated.State n H D S B) : Prop :=
  contains c s ∧ e ≤ s.1.level.val ∧ s.1.level.val < h

def nonemptyChildren (t : Tuple P X δ H D W) :=
  ∀ v, (kids t).Has v → v.1.lo.val ≤ v.1.hi.val

theorem uniquePath (f : Tuple P X δ H D W → ℝ) :
    Route.uniquePath (grammar P X δ H D W) (active c h e) f := by
  intro t _
  obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
  dsimp only at ht
  cases ht <;> simp [Route.carries,System.port,grammar,Decorated.kids,pair,Ordinary.kids,
    active,contains]
  rename_i i a v u hh hu l r j j' _ _ _ _ _ _
  have hstep : i.succ.val = i.castSucc.val + 1 := rfl
  omega

theorem children (t : Tuple P X δ H D W) (hc : nonemptyChildren t) :
    Route.onward (grammar P X δ H D W) (active c h e) t ↔
      contains c (src t) ∧ e < (src t).1.level.val ∧ (src t).1.level.val ≤ h := by
  obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
  dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
  dsimp only at ht
  cases ht <;> cases ex <;>
    simp [Route.onward,Route.carries,System.port,grammar,Decorated.kids,pair,
      Ordinary.kids,Ordinary.src,active,contains,nonemptyChildren,Branch.Has] at hc ⊢
  · omega
  · omega
  · omega
  · omega
  rename_i i a v u hh hu l r j j' _ _ _ _ _ b p q _
  have hv := hc v (some p) (Or.inl ⟨rfl,rfl⟩)
  have hw := hc u (some q) (Or.inr ⟨rfl,rfl⟩)
  have hstep : i.succ.val = i.castSucc.val + 1 := rfl
  omega

theorem starts_iff (he : e < h) (t : Tuple P X δ H D W) (hc : nonemptyChildren t) :
    Route.starts (grammar P X δ H D W) (active c h e) t ↔ visit c h (src t) := by
  rw [Route.starts,children c h e t hc]
  simp only [Route.carries,System.port,grammar,Option.some.injEq,active,visit]
  by_cases hv : contains c (src t) <;> simp [hv]
  omega

theorem ends_iff (he : e < h) (t : Tuple P X δ H D W) (hc : nonemptyChildren t) :
    Route.endsAt (grammar P X δ H D W) (active c h e) t ↔ visit c e (src t) := by
  rw [Route.endsAt,children c h e t hc]
  simp only [Route.carries,System.port,grammar,Option.some.injEq,active,visit]
  by_cases hv : contains c (src t) <;> simp [hv]
  omega

variable [Fintype S] [Fintype A] [Fintype B]
    {ρ : Decorated.State n H D S B → ℝ} {a : Tuple P X δ H D W → ℝ}

theorem nonempty_of_flow (ha : (grammar P X δ H D W).Feasible ρ a)
    {t : Tuple P X δ H D W} (ht : 0 < a t) : nonemptyChildren t := by
  intro v hv
  obtain ⟨hn,hs⟩ := ha.kernel_spec v (ha.child_pos ht hv)
  by_contra hb
  have he : (ha.kernel v).avg (fun _ => 1) = (ha.kernel v).avg (fun _ => 0) := by
    apply Law.avg_congr
    intro i hi
    exact (hb (Ordinary.node_rectangle (forget_valid (hs i hi))).1).elim
  rw [show (ha.kernel v).avg (fun _ => 1) = 1 from hn] at he
  simp [Law.avg] at he

/-- At equal start and terminal heights this identity is immediate.
Otherwise it is the cancellation of the edge equations on the unique
branch containing the chosen physical cut. -/
theorem transport (he : e ≤ h) (ha : (grammar P X δ H D W).Feasible ρ a)
    (f : Tuple P X δ H D W → ℝ) (hs : ∀ t, a t = 0 → f t = 0)
    (hf : ∀ s, active c h e s → Conserved (grammar P X δ H D W) s f) :
    (∑ t with visit c h (src t), f t) = ∑ t with visit c e (src t), f t := by
  rcases he.eq_or_lt with rfl|hlt
  · rfl
  have ht := Route.transport _ _ _ (uniquePath c h e f) hf
  rw [sum_filter,sum_filter] at ht ⊢
  refine Eq.trans ?_ (ht.trans ?_)
  · refine sum_congr rfl fun t _ => ?_
    rcases (ha.nonneg t).eq_or_lt with hz|hp
    · simp [hs t hz.symm]
    simp only [starts_iff c h e hlt t (nonempty_of_flow ha hp)]
  refine sum_congr rfl fun t _ => ?_
  rcases (ha.nonneg t).eq_or_lt with hz|hp
  · simp [hs t hz.symm]
  simp only [ends_iff c h e hlt t (nonempty_of_flow ha hp)]

section Terminal
open Labels
variable {Q C J : Type} (R : Multi.Experiment Q C) (w : Tuple P X δ H D W → C → ℝ)

/-- Only the entries read by this particular request need edge
equations. In particular no joint request for different ranks is used. -/
theorem read (he : e ≤ h) (ha : (grammar P X δ H D W).Feasible ρ a)
    (hs : ∀ t, a t = 0 → ∀ u, w t u = 0)
    (K : Finset Q) (g : (Q → ℝ) → ℝ)
    (hb : ∀ s, active c h e s → ∀ u, Conserved (grammar P X δ H D W) s
      (fun t => w t (R.code K u))) :
    (∑ t with visit c h (src t), R.mean (w t) K g) =
      ∑ t with visit c e (src t), R.mean (w t) K g := by
  apply transport c h e he ha
  · intro t ht
    simp [Multi.Experiment.mean,hs t ht]
  intro s hv
  have hc := combine (G := grammar P X δ H D W) (i := s)
    (fun u t => w t (R.code K u)) (fun u => R.factor K u * g (R.value K u)) (hb s hv)
  simp only [← mul_assoc] at hc
  exact hc

variable [Fintype J] {q : J → ℕ} (T : Multi.Thresholds R.ord q)
    (V : Tuple P X δ H D W → Law (Label q))

/-- The expected discrepancy of a pair of labels at the terminals
equals the sum of the individual paired tests at the target starts.
A representing joint label law is needed only at terminal tuples. -/
theorem terminal_mismatch (he : e ≤ h) (ha : (grammar P X δ H D W).Feasible ρ a)
    (hs : ∀ t, a t = 0 → ∀ u, w t u = 0)
    (hv : ∀ t, visit c e (src t) → R.Realizes (w t) T (V t))
    {i j : J} (hij : i ≠ j) (hq : q i = q j)
    (hb : ∀ s, active c h e s → ∀ r ∈ Ico 1 (q i), ∀ u,
      Conserved (grammar P X δ H D W) s (fun t => w t (R.code (Multi.pairKeys T i j r) u))) :
    (∑ t with visit c e (src t), (V t).avg (fun x => |((x i).val : ℝ) - (x j).val|)) =
      ∑ t with visit c h (src t), ∑ r ∈ Ico 1 (q i),
        R.mean (w t) (Multi.pairKeys T i j r)
          (fun y => |Multi.probe T i r y - Multi.probe T j r y|) := by
  rw [sum_congr rfl fun t ht => (hv t (mem_filter.mp ht).2).mismatch hij hq]
  rw [sum_comm,sum_comm (s := univ.filter (fun t : Tuple P X δ H D W => visit c h (src t)))]
  exact sum_congr rfl fun r hr => (read c h e R w he ha hs _ _ (fun s h' => hb s h' r hr)).symm

end Terminal
end
end IntervalSums.Comparison.Pivot.Band.TargetRoute
