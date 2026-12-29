/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingCopy
public import IntervalSums.SamplingMonotone

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacement with Rademacher charges

Condition on an ordinary tuple for the absolute estimates and on its
outgoing states for the signed cancellation. Both conditional laws below
come from the same enlarged masses. No independence of the continuation
and the incoming sample is used.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Sample
variable {A : Type}

/-- Local observations for a start, a strict shortening, or a zero error.
The laws refer to the samples alone. The optimizer may inspect the entire
outcome while choosing a continuation. -/
inductive Observation (L : Law A) (Y : A → ℝ) : ℝ → Prop where
  | exact (he : L.Supports (fun a => Y a = 0)) : Observation L Y 0
  | start {X G I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype G] [Nonempty G] {F : G → X → ℝ} {R W : ℝ}
      (hR : Complexity F I R) (hW : 0 ≤ W)
      (w : Law X) (hw : w.Normal) (z : A → I → X)
      (hz : ∀ f, L.avg (fun a => f (z a)) = (w.iid I).avg f)
      (choose : A → G)
      (he : L.Supports fun a => Y a = W * ((Law.uniform I).avg
        (fun i => F (choose a) (z a i)) - w.avg (F (choose a)))) :
      Observation L Y (2 * W * R)
  | discard {X G I B C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype G] [Nonempty G]
      [Nonempty (I ↪ B)] [Nonempty (I ↪ C)] {F : G → X → ℝ} {R W : ℝ}
      (hR : Complexity F I R) (hW : 0 ≤ W) (z : A → B ⊕ C → X) (hs : Exchangeable L z)
      (choose : A → G)
      (he : L.Supports fun a => Y a = W * ((Law.uniform B).avg
        (fun b => F (choose a) (z a (.inl b))) -
        (Law.uniform (B ⊕ C)).avg (fun j => F (choose a) (z a j)))) :
      Observation L Y (2 * W * (1 - (Fintype.card B : ℝ) / Fintype.card (B ⊕ C)) * R)

private theorem supported_avg {L : Law A} {f g : A → ℝ} (h : L.Supports fun a => f a = g a) :
    L.avg f = L.avg g := L.avg_congr h

private theorem supported_abs {L : Law A} {f g : A → ℝ} (h : L.Supports fun a => f a = g a) :
    L.avg (fun a => |f a|) = L.avg (fun a => |g a|) :=
  L.avg_congr fun i hi => congrArg abs (h i hi)

theorem Observation.bound {L : Law A} {Y : A → ℝ} {cost : ℝ}
    (h : Observation L Y cost) (hn : L.Normal) : L.avg (fun a => |Y a|) ≤ cost := by
  cases h with
  | exact he =>
    rw [L.avg_congr (g := fun _ => 0) (fun i hi => by rw [he i hi,abs_zero]), L.avg_const hn]
  | start hR hW w hw z hz choose he =>
    refine (supported_abs he).le.trans ?_
    simp only [abs_mul, abs_of_nonneg hW, Law.avg_scale]
    exact (mul_le_mul_of_nonneg_left (start_estimate hR L hn w hw z hz choose) hW).trans_eq
      (by ring)
  | discard hR hW z hs choose he =>
    refine (supported_abs he).le.trans ?_
    simp only [abs_mul, abs_of_nonneg hW, Law.avg_scale]
    exact (mul_le_mul_of_nonneg_left (discard_estimate hR L hn z hs choose) hW).trans_eq
      (by ring)

/-- With outgoing states and subtrees fixed, the scores of every child
slot are fixed. The remaining randomness of selection has the stated law. -/
inductive Copy (L : Law A) (Y : A → ℝ) : Prop where
  | exact (he : L.Supports (fun a => Y a = 0)) : Copy L Y
  | transfer {B I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype B] [DecidableEq B] (J : B → Type) [∀ b, Fintype (J b)]
      [∀ b, Nonempty (I ↪ J b)] (ρ : Law B) (hρ : ρ.Normal)
      (e : A → (I ↪ (Σ b, J b))) (hsel : ∀ f, L.avg (fun a => f (e a)) = (selections J I ρ).avg f)
      (W : ℝ) (score : (Σ b, J b) → ℝ)
      (he : L.Supports fun a => Y a =
        W * (ρ.avg (fun b => (Law.uniform (J b)).avg (fun j => score ⟨b,j⟩)) -
          (Law.uniform I).avg (fun i => score (e a i)))) :
      Copy L Y

theorem Copy.zero {L : Law A} {Y : A → ℝ} (h : Copy L Y) (hn : L.Normal) :
    L.avg Y = 0 := by
  cases h with
  | exact he => exact (supported_avg he).trans (L.avg_const hn _)
  | transfer J ρ hρ e hsel W score he =>
    rw [supported_avg he, Law.avg_scale, Law.avg_sub, L.avg_const hn]
    rw [hsel (fun d => (Law.uniform _).avg (fun i => score (d i))), copied_score J hρ,
      sub_self, mul_zero]

end Sample

namespace System
variable {S T U V B : Type} [Fintype S] [DecidableEq S] [Fintype T]
    {H : System S T} {G : System U V} {ρ : S → ℝ} {a : T → ℝ}
    (h : H.Feasible ρ a)

section Fiber
variable {D : Type} [DecidableEq D] (key : T → D) (b : D)

include h in
theorem fiber_nonneg : 0 ≤ push key a b := sum_nonneg fun _ _ => h.nonneg _

def fiber (h : H.Feasible ρ a) (key : T → D) (b : D) : Law T :=
  ⟨T, inferInstance, fun t => if key t = b then a t / push key a b else 0,
    fun t => by split; exact div_nonneg (h.nonneg t) (fiber_nonneg h key b); exact le_rfl, id⟩

theorem fiber_avg (f : T → ℝ) :
    (fiber h key b).avg f = (∑ t with key t = b, a t * f t) / push key a b := by
  simp only [fiber, Law.avg, id_eq, ite_mul, zero_mul, div_mul_eq_mul_div, sum_div, sum_filter, ite_div, zero_div]

theorem fiber_normal (hb : 0 < push key a b) : (fiber h key b).Normal := by
  rw [Law.Normal, fiber_avg]
  simp only [mul_one]
  exact div_self hb.ne'

theorem fiber_graft_normal (hb : 0 < push key a b) :
    ((fiber h key b).bind (fun t => H.graft t h.kernel)).Normal := by
  rw [Law.Normal, Law.bind_avg]
  refine Eq.trans ?_ (show (fiber h key b).avg (fun _ => 1) = 1 from fiber_normal h key b hb)
  apply Law.avg_congr
  intro t ht
  change 0 < (if key t = b then a t / push key a b else 0) at ht
  split at ht
  · have hp : 0 < a t := (div_pos_iff_of_pos_right hb).mp ht
    exact graft_normal fun s hs => (h.kernel_spec s (h.child_pos hp hs)).1
  · exact (lt_irrefl _ ht).elim

end Fiber
variable [Fintype V] [DecidableEq V] [DecidableEq B]
  (p : Projection H G) (q : Grouping H B)

omit [DecidableEq B] [Fintype V] in
theorem local_of_observation {Y : Tree T → ℝ} {cost : V → ℝ}
    (ho : ∀ v, 0 < push p.tuple a v →
      Sample.Observation ((fiber h p.tuple v).bind (fun t => H.graft t h.kernel)) Y (cost v)) :
    LocalBound p h Y cost := by
  intro v
  rcases (fiber_nonneg h p.tuple v).eq_or_lt with he|hp
  · have hh : ∀ t ∈ univ.filter (fun t => p.tuple t = v), a t = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => h.nonneg _)).mp he.symm
    rw [← he, zero_mul, sum_eq_zero (fun t ht => by rw [hh t ht, zero_mul])]
  · have hh := (ho v hp).bound (fiber_graft_normal h p.tuple v hp)
    rw [Law.bind_avg, fiber_avg, div_le_iff₀ hp, mul_comm (cost v)] at hh
    exact hh

omit [Fintype V] [DecidableEq V] in
theorem centered_of_copy {Y : Tree T → ℝ}
    (hc : ∀ t, 0 < a t → ∀ d, H.Valid (H.src t) (Tree.join t d) →
      Sample.Copy (fiber h q.key (q.key t)) (fun u => Y (Tree.join u d))) :
    q.Centered a Y := by
  intro t ht d hd
  have hp : 0 < push q.key a (q.key t) :=
    ht.trans_le (single_le_sum (f := a) (fun u _ => h.nonneg u)
      (mem_filter.mpr ⟨mem_univ t,rfl⟩))
  have hz := (hc t ht d hd).zero (fiber_normal h q.key (q.key t) hp)
  rw [fiber_avg] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hp.ne'

/-- The enlarged law exposes the requested lists. At an ordinary tuple only
their product law at a start, exchangeability at a discard and the conditional
slot selection law at a copy are used. -/
structure Sampled (p : Projection H G) (q : Grouping H B) (h : H.Feasible ρ a)
    (c : Computation T V) (start discard : V → ℝ) : Prop where
  no_input : ∀ x, H.Accepted x → c.incoming x = 0
  selection : ∀ t, 0 < a t → ∀ d, H.Valid (H.src t) (Tree.join t d) →
    Sample.Copy (fiber h q.key (q.key t)) (fun u => c.copyError (Tree.join u d))
  initial : ∀ v, 0 < push p.tuple a v →
    Sample.Observation ((fiber h p.tuple v).bind (fun t => H.graft t h.kernel))
      (c.startError p) (start v)
  renewal : ∀ v, 0 < push p.tuple a v →
    Sample.Observation ((fiber h p.tuple v).bind (fun t => H.graft t h.kernel))
      c.discardError (discard v)

/-- All computations share one distribution of ordinary solutions. The cost
is zero at an unchanged list and at most
`2 W (1-r/k) R_min` at a shortening, plus `2 W R_k` at a start. -/
theorem sampled_replacement [Fintype B] [Fintype U] [DecidableEq U] {I : Type} [Fintype I]
    (c : I → Computation T V) (start discard : I → V → ℝ)
    (hs : ∀ i, Sampled p q h (c i) (start i) (discard i)) :
    ∃ L, G.Realizes L (push p.state ρ) (push p.tuple a) ∧
      ∑ i, |(∑ t, a t * (c i).terminal t) - L.avg (Tree.accumulate (c i).intended)| ≤
        L.avg (Tree.total (fun v => ∑ i, (start i v + discard i v))) := by
  apply replacement p q h c start discard
  intro i
  exact ⟨(hs i).no_input, centered_of_copy h q (hs i).selection,
    local_of_observation h p (hs i).initial, local_of_observation h p (hs i).renewal⟩

end System
end
end IntervalSums.Flow
