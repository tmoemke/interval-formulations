/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingRenewal
public import IntervalSums.SamplingLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Gluing local sampling laws

The prescribed address probability is common to both ends of each edge.
Multiplying the label-table equation by this number gives balance of the
enlarged flow. Conditional on an ordinary tuple of positive mass, the
enlarged tuple has precisely its local sampling law.
-/
namespace IntervalSums.Flow.System
open Finset
noncomputable section

variable {S T U V : Type} {H : System S T} {G : System U V}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V] {p : Projection H G} {w : V → ℝ}

structure SamplingLaws (p : Projection H G) (w : V → ℝ) where
  nonneg : ∀ v, 0 ≤ w v
  draw : V → Law T
  normal : ∀ v, 0 < w v → (draw v).Normal
  over : ∀ v, 0 < w v → (draw v).Supports (fun t => p.tuple t = v)
  initial : S → ℝ
  initial_nonneg : ∀ s, 0 ≤ initial s
  initial_support : ∀ s, 0 < initial s → H.root s
  initial_total : ∑ s, initial s = 1
  address : S → ℝ
  labels : V → Port → S → ℝ
  rootLabels : S → ℝ
  root_eq : ∀ s, initial s = address s * rootLabels s
  deletion : ∀ v, 0 < w v → ∀ i s,
    (draw v).avg (fun t => if H.port t i = some s then 1 else 0) = address s * labels v i s
  agree : ∀ s, (∑ v, w v * labels v .source s) = rootLabels s +
    ∑ v, w v * (labels v .left s + labels v .right s)

namespace SamplingLaws
variable (d : SamplingLaws p w)

def weight (t : T) := ∑ v, w v * (d.draw v).avg (fun u => if u = t then 1 else 0)

omit [DecidableEq V] in
theorem weight_test (f : T → ℝ) :
    ∑ t, d.weight t * f t = ∑ v, w v * (d.draw v).avg f := by
  simp only [weight, Law.avg, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← mul_sum, sum_comm]
  simp [ite_mul, mul_ite]

omit [DecidableEq V] in
theorem port_weight (i : Port) (s : S) :
    ∑ t with H.port t i = some s, d.weight t = d.address s * ∑ v, w v * d.labels v i s := by
  have he := d.weight_test (fun t => if H.port t i = some s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
  rw [he, mul_sum]
  apply sum_congr rfl
  intro v _
  rcases (d.nonneg v).eq_or_lt with hv|hv
  · rw [← hv, zero_mul, zero_mul, mul_zero]
  · rw [d.deletion _ hv, mul_left_comm]

omit [DecidableEq V] in
theorem feasible : H.Feasible d.initial d.weight := by
  refine ⟨?_,d.initial_nonneg,d.initial_support,d.initial_total,?_⟩
  · intro t
    exact sum_nonneg fun v _ => mul_nonneg (d.nonneg v)
      ((d.draw v).avg_nonneg (fun _ _ => by exact ite_nonneg zero_le_one le_rfl))
  intro s
  have he := congrArg (d.address s * ·) (d.agree s)
  simp only [mul_add, sum_add_distrib, ← d.root_eq] at he
  rw [← d.port_weight, ← d.port_weight, ← d.port_weight] at he
  have hs : (∑ t with H.port t .source = some s, d.weight t) = H.mass d.weight s := by
    exact sum_subtype _ (p := fun t => H.src t = s) (fun t => by simp [port]) d.weight
  rw [hs] at he
  rw [he, sum_filter, sum_filter, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  cases hk : H.kids t <;> simp [port,hk,Branch.multiplicity,Branch.sum,mul_add,mul_ite]

theorem local_test (v : V) (f : T → ℝ) :
    ∑ t with p.tuple t = v, d.weight t * f t = w v * (d.draw v).avg f := by
  rw [sum_filter]
  have he := d.weight_test (fun t => if p.tuple t = v then f t else 0)
  simp only [mul_ite, mul_zero] at he
  rw [he, sum_eq_single v]
  · rcases (d.nonneg v).eq_or_lt with hv|hv
    · simp [← hv]
    exact congrArg (w v * ·) ((d.draw v).avg_congr fun j hj => if_pos (d.over v hv j hj))
  · intro u _ hu
    rcases (d.nonneg u).eq_or_lt with hw|hw
    · simp [← hw]
    rw [(d.draw u).avg_congr (g := fun _ => 0)
      (fun j hj => if_neg (by rw [d.over u hw j hj]; exact hu)),
      Law.avg_const _ (d.normal u hw), mul_zero]
  · simp

theorem recover : push p.tuple d.weight = w := by
  ext v
  have he := d.local_test v (fun _ => 1)
  simp only [mul_one] at he
  rcases (d.nonneg v).eq_or_lt with hv|hv
  · simpa only [push, ← hv, zero_mul] using he
  · rw [show (d.draw v).avg (fun _ => 1) = 1 from d.normal v hv, mul_one] at he
    exact he

theorem conditional {v : V} (hv : 0 < w v) (f : T → ℝ) :
    (fiber d.feasible p.tuple v).avg f = (d.draw v).avg f := by
  rw [fiber_avg, d.recover, d.local_test, mul_div_cancel_left₀ _ hv.ne']

theorem conditional_graft {v : V} (hv : 0 < w v) (f : T → ℝ) :
    ((fiber d.feasible p.tuple v).bind (fun t => H.graft t d.feasible.kernel)).avg
      (fun x => f x.top) = (d.draw v).avg f := by
  rw [Law.bind_avg, d.conditional hv]
  apply Law.avg_congr
  intro j hj
  let t := (d.draw v).draw j
  have ht : 0 < d.weight t := by
    have Hpos : 0 < (d.draw v).avg (fun u => if u = t then 1 else 0) := by
      exact sum_pos' (fun i _ => mul_nonneg ((d.draw v).nonneg i) (by exact ite_nonneg zero_le_one le_rfl))
        ⟨j,mem_univ _,by simpa [t] using hj⟩
    exact sum_pos' (fun u _ => mul_nonneg (d.nonneg u)
      ((d.draw u).avg_nonneg fun _ _ => by exact ite_nonneg zero_le_one le_rfl)) ⟨v,mem_univ _,mul_pos hv Hpos⟩
  have hn : (H.graft t d.feasible.kernel).Normal :=
    graft_normal fun s hs => (d.feasible.kernel_spec s (d.feasible.child_pos ht hs)).1
  exact ((H.graft t d.feasible.kernel).avg_congr (g := fun _ => f t)
    (fun i hi => congrArg f (H.graft_top _ t i hi))).trans (Law.avg_const _ hn _)

/-- If the joint draw factors after deletion of the incoming data, the
selection retains its original law even after fixing the full outgoing key.
The key must include the ordinary tuple. -/
theorem conditional_selection {B D : Type} [DecidableEq B] (q : Grouping H B)
    {t : T} (ht : 0 < d.weight t)
    (hkey : ∀ u, q.key u = q.key t → p.tuple u = p.tuple t)
    (sel : T → D) (P : Law D) (hn : P.Normal) (Q : Law B)
    (hind : ∀ f : D → B → ℝ,
      (d.draw (p.tuple t)).avg (fun u => f (sel u) (q.key u)) =
        P.avg (fun x => Q.avg (f x))) (f : D → ℝ) :
    (fiber d.feasible q.key (q.key t)).avg (fun u => f (sel u)) = P.avg f := by
  let b := q.key t
  let v := p.tuple t
  let χ (j : B) : ℝ := if j = b then 1 else 0
  have hp : 0 < push q.key d.weight b :=
    ht.trans_le (single_le_sum (f := d.weight) (fun u _ => d.feasible.nonneg u)
      (mem_filter.mpr ⟨mem_univ t,rfl⟩))
  have he (g : D → ℝ) :
      (∑ u with q.key u = b, d.weight u * g (sel u)) = w v * (P.avg g * Q.avg χ) := by
    have hh := d.local_test v (fun u => g (sel u) * χ (q.key u))
    have hev : (d.draw v).avg (fun u => g (sel u) * χ (q.key u)) = P.avg g * Q.avg χ := by
      rw [hind (fun x j => g x * χ j)]
      simp only [Law.avg_scale]
      simp only [Law.avg, sum_mul, mul_assoc]
    rw [hev] at hh
    rw [← hh, sum_filter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    unfold χ
    by_cases h : q.key u = b
    · have h' : p.tuple u = v := hkey u h
      rw [if_pos h, if_pos h', if_pos h, mul_one]
    · simp [h]
  have hmass : push q.key d.weight b = w v * Q.avg χ := by
    simpa only [push, mul_one, P.avg_const hn, one_mul] using he (fun _ => 1)
  rw [fiber_avg, div_eq_iff hp.ne', he, hmass]
  ring

/-- Apply the local replacement proof with the feasible enlarged masses
constructed from the joint draws. -/
theorem replacement [Fintype U] [DecidableEq U] {B : Type} [Fintype B] [DecidableEq B]
    {I : Type} [Fintype I] (q : Grouping H B)
    (c : I → Computation T V) (start discard : I → V → ℝ)
    (hs : ∀ i, Sampled p q d.feasible (c i) (start i) (discard i)) :
    ∃ L, G.Realizes L (push p.state d.initial) w ∧
      ∑ i, |(∑ t, d.weight t * (c i).terminal t) - L.avg (Tree.accumulate (c i).intended)| ≤
        L.avg (Tree.total (fun v => ∑ i, (start i v + discard i v))) := by
  have h := sampled_replacement d.feasible p q c start discard hs
  rw [d.recover] at h
  exact h

end SamplingLaws
end
end IntervalSums.Flow.System
