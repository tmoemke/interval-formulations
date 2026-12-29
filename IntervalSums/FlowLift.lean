/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowGlue
public import IntervalSums.Weighted

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacing columns by transition flows

A table must realize the output coordinates and row coefficients of
every column, with no spurious outputs. It may have many expansions
for each column. Equalities of individual totals then give equality
of the constrained projected polytopes.
-/
namespace IntervalSums.Flow
open Finset Classical
noncomputable section

variable {X S T B J D R : Type} [Fintype X] [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) (out : B → T → ℝ) (cost : B → X → ℝ)

def agrees (y : Tree T) (x : X) := ∀ b, y.total (out b) = cost b x

structure Encodes : Prop where
  sound : ∀ y, G.Accepted y → ∃ x, agrees out cost y x
  complete : ∀ x, ∃ y, G.Accepted y ∧ agrees out cost y x

/-- Only the positive mass trees need an interpretation. This also handles
an empty column set, in which case a feasible flow cannot exist. -/
theorem Encodes.decode (h : Encodes G out cost) {ρ : S → ℝ} {a : T → ℝ}
    (ha : G.Feasible ρ a) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 ∧
      ∀ b, ∑ t, a t * out b t = ∑ x, p x * cost b x := by
  let L := ha.law
  have hn : ∑ i, L.weight i = 1 := by simpa [L, Law.Normal, Law.avg] using ha.normal
  have pos : ∃ i, 0 < L.weight i := by
    by_contra! hle
    have hc : ∑ i, L.weight i ≤ 0 := sum_nonpos fun i _ => hle i
    exact (not_le_of_gt zero_lt_one) (hn ▸ hc)
  obtain ⟨i,hi⟩ := pos
  obtain ⟨x₀,_⟩ := h.sound _ (ha.supports i hi)
  have ex (j : L.Ω) : ∃ x, 0 < L.weight j → agrees out cost (L.draw j) x := by
    by_cases hj : 0 < L.weight j
    · obtain ⟨x,hx⟩ := h.sound _ (ha.supports j hj)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨x₀,fun hp => (hj hp).elim⟩
  choose f hf using ex
  let p (x : X) := ∑ j, if f j = x then L.weight j else 0
  refine ⟨p, fun x => sum_nonneg fun j _ => by split <;> simp [L.nonneg], ?_, ?_⟩
  · unfold p
    rw [sum_comm]
    simpa using hn
  · intro b
    rw [← ha.avg_total]
    simp only [p, sum_mul]
    rw [sum_comm (s := (univ : Finset X))]
    refine sum_congr rfl fun j _ => ?_
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    rcases (L.nonneg j).eq_or_lt with he|hp
    · change L.weight j * _ = _
      rw [← he, zero_mul, zero_mul]
    · exact congrArg (L.weight j * ·) (hf j hp b)

theorem Encodes.encode (h : Encodes G out cost) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) :
    ∃ ρ a, G.Feasible ρ a ∧ ∀ b, ∑ t, a t * out b t = ∑ x, p x * cost b x := by
  choose g hg he using h.complete
  let L : Law (Tree T) := ⟨X, inferInstance, p, hp, g⟩
  have hn : L.Normal := by simpa [Law.Normal, Law.avg, L] using hs
  have had : L.Supports G.Accepted := fun i _ => hg i
  have hr := System.realizes_counts hn had
  refine ⟨_,_,hr.feasible,fun b => ?_⟩
  rw [← hr.tuples]
  exact sum_congr rfl fun x _ => congrArg (p x * ·) (he x b)

variable (L : Lift X R) (e : X → J → ℝ) (v : X → D → ℝ)

def coeff : J ⊕ D ⊕ R → X → ℝ
  | .inl j => fun x => e x j
  | .inr (.inl d) => fun x => v x d
  | .inr (.inr r) => L.row r

def projected (F : J ⊕ D ⊕ R → T → ℝ) (rhs : R → ℝ) :
    Set ((J → ℝ) × (D → ℝ)) :=
  {z | ∃ ρ a, G.Feasible ρ a ∧
    (∀ r, ∑ t, a t * F (.inr (.inr r)) t ≤ rhs r) ∧
    (∀ j, ∑ t, a t * F (.inl j) t = z.1 j) ∧
    (∀ d, ∑ t, a t * F (.inr (.inl d)) t = z.2 d)}

theorem Encodes.projection (F : J ⊕ D ⊕ R → T → ℝ) (h : Encodes G F (coeff L e v)) :
    projected G F L.rhs = L.proj (fun x => (e x,v x)) := by
  ext z
  constructor
  · rintro ⟨ρ,a,ha,hr,hj,hd⟩
    obtain ⟨p,hp,hs,hb⟩ := h.decode _ _ _ ha
    refine ⟨p, ⟨hp,hs,fun r => (hb (.inr (.inr r))).symm.trans_le (hr r)⟩, ?_⟩
    apply Prod.ext
    · funext j
      simp only [Lift.mean, Prod.fst_sum, Prod.smul_mk]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (hb (.inl j)).symm.trans (hj j)
    · funext d
      rw [Lift.mean_eval]
      exact (hb (.inr (.inl d))).symm.trans (hd d)
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨ρ,a,ha,hb⟩ := h.encode _ _ _ p hp.nonneg hp.total
    refine ⟨ρ,a,ha,fun r => (hb (.inr (.inr r))).trans_le (hp.bound r), ?_, ?_⟩
    · intro j
      simp only [Lift.mean, Prod.fst_sum, Prod.smul_mk]
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hb (.inl j)
    · intro d
      rw [Lift.mean_eval]
      exact hb (.inr (.inl d))

open Columns

/-- Apply the one-row argument directly to the transition LP. It suffices
to implement the rounded coordinates and penalty as local outputs. -/
theorem weighted_flow {n : ℕ} {A S' I : Type} [Fintype I] [Fintype D] [Fintype A]
    (P : Instance n A S' I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (m : ℕ) (w : D → ℝ) (hu : Scale.Certified P U) (hn : 0 < n)
    (hm : (2:ℝ)^19 ≤ 2^m * ε)
    (F : (Fin n × A) ⊕ D ⊕ Unit → T → ℝ)
    (h : Encodes G F (coeff (oneRow P U m w) (marginal P U) (rounded P U m w))) :
    let Q := projected G F (fun _ => 324 / 2^m * mass w)
    near w ε (jointHull P) Q ∧ near w ε Q (jointHull P) := by
  letI : Fintype (RankData n U.H) := Optimization.rankFintype n U.H
  have he := h.projection _ _ _ _ _
  dsimp only
  rw [show projected G F (fun _ => 324 / 2^m * mass w) = weightedPolytope P U m w from he]
  exact weighted P U m w hu hn hm

end
end IntervalSums.Flow
