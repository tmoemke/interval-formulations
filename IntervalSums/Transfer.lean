/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MeetingRoute
public import IntervalSums.TargetRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transporting terminal count discrepancies to the source

For each threshold the target and the source can expose different
records. At the start we need only domination by the retained test.
At the meeting the test can again lose restrictions. Both inequalities
are applied to unnormalized masses.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Flow Decorated Labels
noncomputable section

variable {B : Type} {k : ℕ} (turn : B → Fin (2^k)) {W : Rules B}
    {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (cut : Fin (n+1)) (h : ℕ)
    (F G E : Tuple P X δ H D W → ℝ)

variable [Fintype S] [Fintype A] [Fintype B]
namespace MeetingRoute
variable (side : Bool) (p q : List Bool)

/-- A fixed comparison goes from the start on the target arm back
through the meeting and down the source arm. -/
structure Link : Prop where
  length : p.length = q.length
  fits : p.length+1 ≤ k
  nonneg : ∀ t, 0 ≤ F t
  target : ∀ t, 0 ≤ G t
  up : ∀ s, onPath turn h s 0 0 (side :: p) → Conserved (grammar P X δ H D W) s F
  down : ∀ s, onPath turn h s 0 0 ((!side) :: q) → Conserved (grammar P X δ H D W) s G
  gap : ∀ t, blocked turn h t 1 side.toNat p → F t = 0
  absent : ∀ t, MarkRoute.source (h+p.length+1) (src t) →
    sends (!side) t → ¬ sends side t → G t = 0
  split : ∀ t, MarkRoute.source (h+p.length+1) (src t) →
    (∃ v u, kids t = .split v u) → G t ≤ F t
  start : ∀ t, TargetRoute.visit cut h (src t) →
    E t ≤ if visit turn h (q.length+1) (address (!side).toNat q) (src t) then G t else 0

variable {turn cut h F G E side p q}

theorem Link.bound (L : Link turn cut h F G E side p q) (ht : MarkRoute.Tracks W turn) :
    (∑ t with TargetRoute.visit cut h (src t), E t) ≤ atBlock turn F h side p := by
  have H := transport turn F G h side p q ht L.fits L.length
    (along_of_conserved turn F h (side :: p) 0 0 L.up)
    (along_of_conserved turn G h ((!side) :: q) 0 0 L.down)
    L.nonneg L.target (missed_zero turn F h p 1 side.toNat L.gap) L.absent L.split
  refine le_trans ?_ H
  rw [atBlock,mass,sum_filter,sum_filter]
  refine sum_le_sum fun t _ => ?_
  split
  · exact L.start t ‹_›
  · split <;> [exact L.target t; exact le_rfl]

/-- The diagonal case has no meeting. -/
theorem self_bound (hn : ∀ t, 0 ≤ F t)
    (hl : ∀ t, TargetRoute.visit cut h (src t) → E t ≤ F t) :
    (∑ t with TargetRoute.visit cut h (src t), E t) ≤
      ∑ t with MarkRoute.source h (src t), F t := by
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun t _ => ?_
  split
  · rename_i ht
    rw [if_pos (show MarkRoute.source h (src t) from ⟨ht.2,ht.1.1⟩)]
    exact hl t ht
  · split <;> [exact hn t; exact le_rfl]

end MeetingRoute

variable {turn cut h F E}

/-- A source on the same block is allowed, as is either direction
through a meeting. The source arm has its own entries at intermediate
tuples. Only at its lower end do we compare it with the source table. -/
def Reaches (turn : B → Fin (2^k)) (cut : Fin (n+1)) (h : ℕ)
    (F E : Tuple P X δ H D W → ℝ) :=
  (∀ t, TargetRoute.visit cut h (src t) → E t ≤ F t) ∨
    ∃ U G side p q, MeetingRoute.Link turn cut h U G E side p q ∧
      ∀ t, MarkRoute.source h (src t) → U t ≤ F t

theorem Reaches.bound (hr : Reaches turn cut h F E) (ht : MarkRoute.Tracks W turn)
    (hn : ∀ t, 0 ≤ F t) :
    (∑ t with TargetRoute.visit cut h (src t), E t) ≤
      ∑ t with MarkRoute.source h (src t), F t := by
  rcases hr with hl | ⟨U,G,side,p,q,L,hu⟩
  · exact MeetingRoute.self_bound hn hl
  refine (L.bound ht).trans ?_
  unfold MeetingRoute.atBlock MeetingRoute.mass
  refine le_trans (sum_le_sum (g := F) ?_) ?_
  · intro t h'
    obtain ⟨_,hs,b,hb,_⟩ := mem_filter.mp h'
    exact hu t ⟨hs,Option.isSome_iff_exists.mpr ⟨b,hb⟩⟩
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hn t)
  intro t h'
  obtain ⟨_,hs,b,hb,_⟩ := mem_filter.mp h'
  exact mem_filter.mpr ⟨mem_univ _,hs,Option.isSome_iff_exists.mpr ⟨b,hb⟩⟩

variable {ρ : Decorated.State n H D S B → ℝ} {a : Tuple P X δ H D W → ℝ}
    {Q C J : Type} [Fintype J] {q : J → ℕ} (R : Multi.Experiment Q C)
    (w : Tuple P X δ H D W → C → ℝ) (T : Multi.Thresholds R.ord q)
    (V : Tuple P X δ H D W → Law (Label q))

/-- The expected absolute raw/proxy count discrepancy at all terminal
tuples is bounded by the sum of the source test masses. This uses one
route per threshold, with no joint request over thresholds. -/
theorem terminal_to_source (ht : MarkRoute.Tracks W turn) {e : ℕ} (he : e ≤ h)
    (ha : (grammar P X δ H D W).Feasible ρ a)
    (hs : ∀ t, a t = 0 → ∀ u, w t u = 0)
    (hv : ∀ t, TargetRoute.visit cut e (src t) → R.Realizes (w t) T (V t))
    {i j : J} (hij : i ≠ j) (hq : q i = q j)
    (hb : ∀ s, TargetRoute.active cut h e s → ∀ r ∈ Ico 1 (q i), ∀ u,
      Conserved (grammar P X δ H D W) s (fun t => w t (R.code (Multi.pairKeys T i j r) u)))
    (f : ℕ → Tuple P X δ H D W → ℝ)
    (hn : ∀ r ∈ Ico 1 (q i), ∀ t, 0 ≤ f r t)
    (hr : ∀ r ∈ Ico 1 (q i), Reaches turn cut h (f r)
      (fun t => R.mean (w t) (Multi.pairKeys T i j r)
        (fun y => |Multi.probe T i r y - Multi.probe T j r y|))) :
    (∑ t with TargetRoute.visit cut e (src t), (V t).avg (fun x =>
      |((x i).val : ℝ) - (x j).val|)) ≤
      ∑ t with MarkRoute.source h (src t), ∑ r ∈ Ico 1 (q i), f r t := by
  rw [TargetRoute.terminal_mismatch cut h e R w T V he ha hs hv hij hq hb, sum_comm,
    sum_comm (s := univ.filter (fun t : Tuple P X δ H D W => MarkRoute.source h (src t)))]
  exact sum_le_sum fun r h' => (hr r h').bound ht (hn r h')

end
end IntervalSums.Comparison.Pivot.Band
