/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingGlue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Gluing unnormalized joint laws

One finite law above an ordinary tuple carries all the enlarged data
together. Its mass is the ordinary tuple mass. The edge equations only
use the totals over tuples at a port, so neither the law nor the label
entries need to be divided by the tuple mass.

The last section connects these equations to the conditional formulation
in `SamplingLaws`. It reuses the fibre of the same enlarged measure.
-/

namespace IntervalSums.Flow.System
open Finset
noncomputable section

variable {S T U V : Type} {H : System S T} {G : System U V}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V] {p : Projection H G} {w : V → ℝ}

structure JointSampling (p : Projection H G) (w : V → ℝ) where
  draw : V → Law T
  total : ∀ v, (draw v).avg (fun _ => 1) = w v
  over : ∀ v, (draw v).Supports (fun t => p.tuple t = v)
  initial : S → ℝ
  initial_nonneg : ∀ s, 0 ≤ initial s
  initial_support : ∀ s, 0 < initial s → H.root s
  initial_total : ∑ s, initial s = 1
  address : S → ℝ
  labels : Port → S → ℝ
  rootLabels : S → ℝ
  root_eq : ∀ s, initial s = address s * rootLabels s
  deletion : ∀ i s, (∑ v, (draw v).avg (fun t => if H.port t i = some s then 1 else 0)) =
    address s * labels i s
  agree : ∀ s, labels .source s = rootLabels s + (labels .left s + labels .right s)

namespace JointSampling

/-- It suffices to check deletion one ordinary tuple at a time.
Each row of `entries` already contains its ordinary tuple mass. -/
def ofRows (draw : V → Law T) (total : ∀ v, (draw v).avg (fun _ => 1) = w v)
    (over : ∀ v, (draw v).Supports (fun t => p.tuple t = v))
    (initial : S → ℝ) (initial_nonneg : ∀ s, 0 ≤ initial s)
    (initial_support : ∀ s, 0 < initial s → H.root s) (initial_total : ∑ s, initial s = 1)
    (address : S → ℝ) (entries : V → Port → S → ℝ) (rootLabels : S → ℝ)
    (root_eq : ∀ s, initial s = address s * rootLabels s)
    (deletion : ∀ v i s, (draw v).avg (fun t => if H.port t i = some s then 1 else 0) =
      address s * entries v i s)
    (agree : ∀ s, (∑ v, entries v .source s) = rootLabels s +
      ∑ v, (entries v .left s + entries v .right s)) : JointSampling p w where
  draw := draw
  total := total
  over := over
  initial := initial
  initial_nonneg := initial_nonneg
  initial_support := initial_support
  initial_total := initial_total
  address := address
  labels i s := ∑ v, entries v i s
  rootLabels := rootLabels
  root_eq := root_eq
  deletion i s := by simp only [deletion, mul_sum]
  agree s := by simpa only [sum_add_distrib] using agree s

variable (d : JointSampling p w)

include d in
omit [Fintype T] [DecidableEq T] [DecidableEq V] in
theorem nonneg (v : V) : 0 ≤ w v :=
  (d.total v) ▸ (d.draw v).avg_nonneg (f := fun _ => 1) (fun _ _ => zero_le_one)

def weight (t : T) := ∑ v, (d.draw v).avg (fun u => if u = t then 1 else 0)

omit [DecidableEq V] in
theorem weight_test (f : T → ℝ) :
    ∑ t, d.weight t * f t = ∑ v, (d.draw v).avg f := by
  simp only [weight, Law.avg, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  simp [ite_mul, mul_ite]

/-- Every test of the joint data is recovered on its fibre, even at mass zero. -/
theorem local_test (v : V) (f : T → ℝ) :
    ∑ t with p.tuple t = v, d.weight t * f t = (d.draw v).avg f := by
  rw [sum_filter]
  have he := d.weight_test (fun t => if p.tuple t = v then f t else 0)
  simp only [mul_ite, mul_zero] at he
  rw [he, sum_eq_single v]
  · exact (d.draw v).avg_congr fun j hj => if_pos (d.over v j hj)
  · intro u _ hu
    rw [(d.draw u).avg_congr (g := fun _ => 0)
      (fun j hj => if_neg (by rw [d.over u j hj]; exact hu))]
    simp [Law.avg]
  · simp

theorem recover : push p.tuple d.weight = w := by
  funext v
  simpa only [push, mul_one] using (d.local_test v (fun _ => 1)).trans (d.total v)

omit [DecidableEq V] in
theorem port_weight (i : Port) (s : S) :
    ∑ t with H.port t i = some s, d.weight t = d.address s * d.labels i s := by
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using
    (d.weight_test (fun t => if H.port t i = some s then 1 else 0)).trans (d.deletion i s)

omit [DecidableEq V] in
theorem feasible : H.Feasible d.initial d.weight := by
  refine ⟨?_, d.initial_nonneg, d.initial_support, d.initial_total, ?_⟩
  · intro t
    exact sum_nonneg fun v _ => (d.draw v).avg_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  intro s
  have he := congrArg (d.address s * ·) (d.agree s)
  simp only [mul_add, ← d.root_eq] at he
  rw [← d.port_weight, ← d.port_weight, ← d.port_weight] at he
  have hs : (∑ t with H.port t .source = some s, d.weight t) = H.mass d.weight s :=
    sum_subtype _ (p := fun t => H.src t = s) (fun t => by simp [port]) d.weight
  rw [hs] at he
  rw [he, sum_filter, sum_filter, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  cases hk : H.kids t <;> simp [port, hk, Branch.multiplicity, Branch.sum, mul_add, mul_ite]

/-- Erasure recovers the ordinary masses from the very same tree draw. -/
theorem glue [Fintype U] [DecidableEq U] :
    ∃ L, H.Realizes L d.initial d.weight ∧
      G.Realizes (L.map (Tree.map p.tuple)) (push p.state d.initial) w := by
  refine ⟨d.feasible.law, d.feasible.realizes, ?_⟩
  simpa only [d.recover] using d.feasible.realizes.project p

/-- The expected sum over occurrences of a given ordinary tuple tests its
whole joint law, including correlations among different records. -/
theorem tree_test {L : Law (Tree T)} (hL : H.Realizes L d.initial d.weight)
    (v : V) (f : T → ℝ) :
    L.avg (Tree.total (fun t => if p.tuple t = v then f t else 0)) = (d.draw v).avg f := by
  rw [hL.tuples, ← d.local_test v f, sum_filter]
  simp only [mul_ite, mul_zero]

theorem project [Fintype U] [DecidableEq U] : G.Feasible (push p.state d.initial) w := by
  obtain ⟨_, _, h⟩ := d.glue
  exact h.feasible

/-- All terminal tests use the given unnormalized laws. A single projected
tree law witnesses the replacement bound for every computation together. -/
theorem replacement [Fintype U] [DecidableEq U] {B : Type} [Fintype B] [DecidableEq B]
    {I : Type} [Fintype I] (q : Grouping H B) (c : I → Computation T V)
    (start discard : I → V → ℝ)
    (hs : ∀ i, Sampled p q d.feasible (c i) (start i) (discard i)) :
    ∃ L, G.Realizes L (push p.state d.initial) w ∧
      ∑ i, |(∑ v, (d.draw v).avg (c i).terminal) - L.avg (Tree.accumulate (c i).intended)| ≤
        L.avg (Tree.total (fun v => ∑ i, (start i v + discard i v))) := by
  simpa only [d.recover, d.weight_test] using sampled_replacement d.feasible p q c start discard hs

section Conditional

/-- The factor on the left eliminates the conditioning denominator. -/
theorem fiber_test (v : V) (f : T → ℝ) :
    w v * (fiber d.feasible p.tuple v).avg f = (d.draw v).avg f := by
  rw [fiber_avg, d.recover, d.local_test]
  rcases (d.nonneg v).eq_or_lt with hv | hv
  · have hz := d.total v
    rw [← hv, Law.avg] at hz
    simp only [mul_one] at hz
    have h := (sum_eq_zero_iff_of_nonneg (fun i _ => (d.draw v).nonneg i)).mp hz
    rw [← hv, zero_mul, Law.avg]
    exact (sum_eq_zero fun i hi => by rw [h i hi, zero_mul]).symm
  · exact mul_div_cancel₀ _ hv.ne'

private theorem fiber_port (v : V) (hv : 0 < w v) (i : Port) (s : S) :
    let a := (fiber d.feasible p.tuple v).avg (fun t => if H.port t i = some s then 1 else 0)
    a = d.address s * (a / d.address s) := by
  intro a
  by_cases hs : d.address s = 0
  · have h := d.deletion i s
    rw [hs, zero_mul] at h
    have hz := (sum_eq_zero_iff_of_nonneg (fun u _ =>
      (d.draw u).avg_nonneg (fun _ _ => ite_nonneg zero_le_one le_rfl))).mp h v (mem_univ v)
    rw [← d.fiber_test] at hz
    rw [hs, zero_mul]
    exact (mul_eq_zero.mp hz).resolve_left hv.ne'
  · exact (mul_div_cancel₀ _ hs).symm

/-- Turn the unnormalized equations into the conditional interface.
At an address of mass zero all port masses vanish, and the conditional
label entries and root entry can all be set to zero. -/
def toSamplingLaws : SamplingLaws p w where
  nonneg := d.nonneg
  draw v := fiber d.feasible p.tuple v
  normal v hv := fiber_normal d.feasible p.tuple v (by rwa [d.recover])
  over := by
    intro v _ t ht
    change T at t
    change 0 < (if p.tuple t = v then d.weight t / push p.tuple d.weight v else 0) at ht
    split at ht
    · assumption
    · exact (lt_irrefl _ ht).elim
  initial := d.initial
  initial_nonneg := d.initial_nonneg
  initial_support := d.initial_support
  initial_total := d.initial_total
  address := d.address
  labels v i s := (fiber d.feasible p.tuple v).avg
    (fun t => if H.port t i = some s then 1 else 0) / d.address s
  rootLabels s := d.initial s / d.address s
  root_eq := by
    intro s
    by_cases hs : d.address s = 0
    · simp [d.root_eq, hs]
    · exact (mul_div_cancel₀ _ hs).symm
  deletion := d.fiber_port
  agree := by
    intro s
    simp only [mul_add, sum_add_distrib, ← mul_div_assoc, d.fiber_test, ← sum_div,
      d.deletion, ← add_div, d.agree, d.root_eq, mul_add]

theorem draw_test (v : V) (f : T → ℝ) :
    w v * (d.toSamplingLaws.draw v).avg f = (d.draw v).avg f :=
  d.fiber_test v f

theorem toSamplingLaws_weight : d.toSamplingLaws.weight = d.weight := by
  funext t
  exact sum_congr rfl fun v _ => d.draw_test v _

/-- Check conditional test identities by an unnormalized equation. -/
theorem draw_eq_iff {v : V} (hv : 0 < w v) (f : T → ℝ) (r : ℝ) :
    (d.toSamplingLaws.draw v).avg f = r ↔ (d.draw v).avg f = w v * r := by
  rw [← d.draw_test v f, mul_right_inj' hv.ne']

theorem exchangeable {X J : Type} {v : V} (hv : 0 < w v) {z : T → J → X}
    (h : Sample.Exchangeable (d.draw v) z) :
    Sample.Exchangeable (d.toSamplingLaws.draw v) z := by
  intro τ f
  rw [d.draw_eq_iff hv, d.draw_test]
  exact h τ f

end Conditional
end JointSampling
end
end IntervalSums.Flow.System
