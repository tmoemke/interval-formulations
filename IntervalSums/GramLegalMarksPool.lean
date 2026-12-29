/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grouping mark observations in a rank sampler

A seed read from a sampled tree may be correlated with its ranks.
For the search bound it suffices to renew the seed at each individual
mark, pooled over the realized sites of one height, orientation and
distance. Empty groups have zero mass.
-/
namespace IntervalSums.TurnRead.Physical.Build.MarkPool
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

noncomputable section

abbrev Group (H m : ℕ) := Fin (H+1) × Option Bool × Fin (Full.cap m)

variable {n H m M : ℕ} {I Ω : Type} [Fintype I]

def group (G : Site n H m) : Group H m := (G.h,G.dir,G.d)

variable (K : Law Ω) (R : Ω → RankData n H) (seed : Ω → PhysicalSeeds m M)

def pairs (t : Group H m) : Law (PairSample m M) where
  Ω := K.Ω × Site n H m
  finite := inferInstance
  weight j := if group j.2 = t ∧ j.2.Realized (R (K.draw j.1)) then K.weight j.1 else 0
  nonneg j := by split <;> first | exact K.nonneg _ | exact le_rfl
  draw j := j.2.pair M R (K.draw j.1) (seed (K.draw j.1))

def Fresh (D : Heights n I H) :=
  ∀ t : Group H m, PairSample.Fresh D t.1.val t.2.2 (pairs K R seed t)

theorem pairs_sum (f : Group H m → PairSample m M → ℝ) :
    (∑ t, (pairs K R seed t).avg (f t)) =
      K.avg (fun x => ∑ G : Site n H m,
        if G.Realized (R x) then f (group G) (G.pair M R x (seed x)) else 0) := by
  have each (t : Group H m) : (pairs K R seed t).avg (f t) =
      ∑ j : K.Ω, ∑ G : Site n H m,
        (if group G = t ∧ G.Realized (R (K.draw j)) then K.weight j else 0) *
          f t (G.pair M R (K.draw j) (seed (K.draw j))) := by
    simp only [Law.avg,pairs,Fintype.sum_prod_type]
  simp_rw [each]
  unfold Law.avg
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun G _ => ?_
  by_cases h : G.Realized (R (K.draw j)) <;> simp [h,ite_mul]

variable (D : Heights n I H) (α : I → ℝ)

def risk (t : Group H m) (x : PairSample m M) :=
  2 / (2:ℝ)^(m-t.2.2.val/2) * x.loss D t.1.val t.2.2 t.2.1 α

def mass (t : Group H m) (x : PairSample m M) :=
  x.budget D t.1.val t.2.2 t.2.1 α / (2:ℝ)^(m-t.2.2.val/2)

theorem pooled_charge (hf : Fresh K R seed D) :
    K.avg (fun x => ∑ G : Site n H m, if G.Realized (R x) then
      risk D α (group G) (G.pair M R x (seed x)) else 0) ≤
    4 * K.avg (fun x => ∑ G : Site n H m, if G.Realized (R x) then
      mass D α (group G) (G.pair M R x (seed x)) else 0) := by
  rw [← pairs_sum K R seed (risk D α),← pairs_sum K R seed (mass D α),mul_sum]
  refine sum_le_sum fun t _ => ?_
  let L := pairs K R seed t
  let c := (2:ℝ)^(m-t.2.2.val/2)
  have he : mass D α t = fun x : PairSample m M =>
      c⁻¹ * x.budget D t.1.val t.2.2 t.2.1 α := by
    funext x
    rw [mass,div_eq_mul_inv,mul_comm]
  rw [he,Law.avg_scale]
  unfold risk
  rw [Law.avg_scale]
  have h := PairSample.charge D t.1.val t.2.2 t.2.1 α L (hf t)
  exact (mul_le_mul_of_nonneg_left h (show 0 ≤ 2 / c by unfold c; positivity)).trans_eq (by ring)

end
end IntervalSums.TurnRead.Physical.Build.MarkPool
