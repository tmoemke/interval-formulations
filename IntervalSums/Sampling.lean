/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingGlue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacement on a tree of choices

The inputs are local draws over each ordinary tuple with the edge deletion
and agreement equations, and the description of each computation. The
hypotheses on scalar errors below are exact identities on legal subtrees.
No probability law on complete trees is assumed. The construction produces
one ordinary law for all computations, including computations starting
below a shared state.
-/
namespace IntervalSums.Flow.System.SamplingLaws
open Finset Sample
noncomputable section

variable {S T U V : Type} {H : System S T} {G : System U V}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    [Fintype V] [DecidableEq V] {p : Projection H G} {w : V → ℝ}
    (d : SamplingLaws p w)

/-- Only positive-mass legal continuations need be interpreted. -/
def Here (v : V) (x : Tree T) :=
  p.tuple x.top = v ∧ 0 < d.weight x.top ∧ H.Valid (H.src x.top) x

def atTuple (v : V) :=
  (fiber d.feasible p.tuple v).bind (fun t => H.graft t d.feasible.kernel)

theorem atTuple_here {v : V} (hv : 0 < w v) : (d.atTuple v).Supports (d.Here v) := by
  let L := fiber d.feasible p.tuple v
  refine Law.mix_support L.weight L.nonneg (fun t => H.graft (L.draw t) d.feasible.kernel) ?_
  intro t ht
  change T at t
  change 0 < (if p.tuple t = v then d.weight t / push p.tuple d.weight v else 0) at ht
  rw [d.recover] at ht
  split at ht
  · have hp : 0 < d.weight t := (div_pos_iff_of_pos_right hv).mp ht
    have hg := graft_support (G := H) (K := d.feasible.kernel) (t := t)
      fun s hs => (d.feasible.kernel_spec s (d.feasible.child_pos hp hs)).2
    intro j hj
    change d.Here v ((H.graft t d.feasible.kernel).draw j)
    rw [Here, H.graft_top _ t j hj]
    exact ⟨‹_›,hp,hg j hj⟩
  · exact (lt_irrefl _ ht).elim

/-- Either there is no error, or this is a start or a strict shortening.
The distributional tests concern the tuple alone. The continuation can
depend on the whole subtree. -/
inductive Lists (d : SamplingLaws p w) (v : V) (Y : Tree T → ℝ) : ℝ → Prop where
  | exact (he : ∀ x, d.Here v x → Y x = 0) : Lists d v Y 0
  | start {X F I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype F] [Nonempty F] {f : F → X → ℝ} {R W : ℝ}
      (hR : Complexity f I R) (hW : 0 ≤ W)
      (records : Law X) (hn : records.Normal) (z : T → I → X)
      (hz : ∀ g, (d.draw v).avg (fun t => g (z t)) = (records.iid I).avg g)
      (choose : Tree T → F)
      (he : ∀ x, d.Here v x → Y x = W * ((Law.uniform I).avg
        (fun i => f (choose x) (z x.top i)) - records.avg (f (choose x)))) :
      Lists d v Y (2 * W * R)
  | discard {X F I B C : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype F] [Nonempty F]
      [Nonempty (I ↪ B)] [Nonempty (I ↪ C)] {f : F → X → ℝ} {R W : ℝ}
      (hR : Complexity f I R) (hW : 0 ≤ W) (z : T → B ⊕ C → X)
      (hz : Exchangeable (d.draw v) z) (choose : Tree T → F)
      (he : ∀ x, d.Here v x → Y x = W * ((Law.uniform B).avg
        (fun b => f (choose x) (z x.top (.inl b))) -
        (Law.uniform (B ⊕ C)).avg (fun j => f (choose x) (z x.top j)))) :
      Lists d v Y (2 * W * (1 - (Fintype.card B : ℝ) / Fintype.card (B ⊕ C)) * R)

theorem observe {v : V} {Y : Tree T → ℝ} {cost : ℝ} (hv : 0 < w v)
    (h : d.Lists v Y cost) : Observation (d.atTuple v) Y cost := by
  cases h with
  | exact he => exact .exact fun j hj => he _ (d.atTuple_here hv j hj)
  | start hR hW records hn z hz choose he =>
    refine .start hR hW records hn (fun x => z x.top) ?_ choose
      (fun j hj => he _ (d.atTuple_here hv j hj))
    exact fun g => (d.conditional_graft hv (fun t => g (z t))).trans (hz g)
  | discard hR hW z hz choose he =>
    refine .discard hR hW (fun x => z x.top) ?_ choose
      (fun j hj => he _ (d.atTuple_here hv j hj))
    intro τ g
    exact (d.conditional_graft hv (fun t => g (fun j => z t (τ j)))).trans
      ((hz τ g).trans (d.conditional_graft hv (fun t => g (z t))).symm)

variable {B : Type} [DecidableEq B] (q : Grouping H B)

/-- A split fixes a list of scores for every child. Selection and outgoing
observations are independent after deleting the incoming data. -/
inductive SelectionData (d : SamplingLaws p w) (q : Grouping H B)
    (t : T) (Y : T → ℝ) : Prop where
  | exact (he : ∀ u, q.key u = q.key t → 0 < d.weight u → Y u = 0) : SelectionData d q t Y
  | transfer {C I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      [Fintype C] [DecidableEq C] (J : C → Type) [∀ c, Fintype (J c)]
      [∀ c, Nonempty (I ↪ J c)] (ρ : Law C) (hρ : ρ.Normal)
      (e : T → I ↪ (Σ c, J c)) (Q : Law B)
      (hind : ∀ f : (I ↪ (Σ c, J c)) → B → ℝ,
        (d.draw (p.tuple t)).avg (fun u => f (e u) (q.key u)) =
          (selections J I ρ).avg (fun x => Q.avg (f x)))
      (W : ℝ) (score : (Σ c, J c) → ℝ)
      (he : ∀ u, q.key u = q.key t → 0 < d.weight u → Y u =
        W * (ρ.avg (fun c => (Law.uniform (J c)).avg (fun j => score ⟨c,j⟩)) -
          (Law.uniform I).avg (fun i => score (e u i)))) :
      SelectionData d q t Y

omit [DecidableEq V] in
theorem fiber_support {t : T} (ht : 0 < d.weight t) :
    (fiber d.feasible q.key (q.key t)).Supports
      (fun u => q.key u = q.key t ∧ 0 < d.weight u) := by
  intro u hu
  change T at u
  have hp : 0 < push q.key d.weight (q.key t) :=
    ht.trans_le (single_le_sum (f := d.weight) (fun u _ => d.feasible.nonneg u)
      (mem_filter.mpr ⟨mem_univ t,rfl⟩))
  change 0 < (if q.key u = q.key t then d.weight u / push q.key d.weight (q.key t) else 0) at hu
  split at hu
  · exact ⟨‹_›,(div_pos_iff_of_pos_right hp).mp hu⟩
  · exact (lt_irrefl _ hu).elim

theorem select {t : T} {Y : T → ℝ} (ht : 0 < d.weight t)
    (hkey : ∀ u, q.key u = q.key t → p.tuple u = p.tuple t)
    (h : d.SelectionData q t Y) : Copy (fiber d.feasible q.key (q.key t)) Y := by
  cases h with
  | exact he =>
    exact .exact fun j hj => he _ (d.fiber_support q ht j hj).1 (d.fiber_support q ht j hj).2
  | transfer J ρ hρ e Q hind W score he =>
    exact .transfer J ρ hρ e (d.conditional_selection q ht hkey e _
      (selections_normal J hρ) Q hind) W score
      (fun j hj => he _ (d.fiber_support q ht j hj).1 (d.fiber_support q ht j hj).2)

/-- Replacement in terms of ordinary-tuple sampling kernels.
All edge constraints, deletion identities and permutation conditions are
local. The resulting global distribution can depend on the weights. -/
theorem replace [Fintype B] [Fintype U] [DecidableEq U] {I : Type} [Fintype I]
    (c : I → Computation T V) (start discard : I → V → ℝ)
    (hkey : ∀ t u, q.key u = q.key t → p.tuple u = p.tuple t)
    (hroot : ∀ i x, H.Accepted x → (c i).incoming x = 0)
    (hstart : ∀ i v, 0 < w v → d.Lists v ((c i).startError p) (start i v))
    (hdiscard : ∀ i v, 0 < w v → d.Lists v (c i).discardError (discard i v))
    (hcopy : ∀ i t, 0 < d.weight t → ∀ r, H.Valid (H.src t) (Tree.join t r) →
      d.SelectionData q t (fun u => (c i).copyError (Tree.join u r))) :
    ∃ L, G.Realizes L (push p.state d.initial) w ∧
      ∑ i, |(∑ v, w v * (d.draw v).avg (c i).terminal) -
        L.avg (Tree.accumulate (c i).intended)| ≤
        L.avg (Tree.total (fun v => ∑ i, (start i v + discard i v))) := by
  have hs : ∀ i, Sampled p q d.feasible (c i) (start i) (discard i) := by
    intro i
    refine ⟨hroot i, ?_, ?_, ?_⟩
    · exact fun t ht r hr => d.select q ht (hkey t) (hcopy i t ht r hr)
    · intro v hv
      rw [d.recover] at hv
      exact d.observe hv (hstart i v hv)
    · intro v hv
      rw [d.recover] at hv
      exact d.observe hv (hdiscard i v hv)
  simpa only [d.weight_test] using d.replacement q c start discard hs

end
end IntervalSums.Flow.System.SamplingLaws
