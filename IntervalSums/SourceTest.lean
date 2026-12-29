/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FullSource
public import IntervalSums.PhysicalRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One raw versus proxy test at a source

A terminal asks for a one-based threshold rank. At the source, sum over
the replies to the full search, retaining just one local raw number.
The sum of these test masses over ranks and incidences is exactly the
loss bounded by the source comparison argument.
-/
namespace IntervalSums.Comparison.Pivot.Band.Full
open Classical Finset Anchor Subdivision Subdivision.Witness Flow.Transcript
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I : Type} [Fintype I]
    (u : Full a D d f c) (α r : I → ℝ) (L : Tables u C U hU) (t : Seed U hU)

def markNo (a : ℕ) (j : Fin (perfect a).size) := (perfect a).orderAt 0 j + 1

theorem markNo_range (j : Fin (perfect a).size) : markNo a j ∈ Ico 1 (2^a) := by
  have ht : (perfect a).orderAt 0 j < (perfect a).size := (rankEquiv (perfect a) j).isLt
  have he := perfect_size a
  rw [mem_Ico,markNo]
  omega

theorem markNo_injective (a : ℕ) : Function.Injective (markNo a) := by
  intro i j h
  exact (rankEquiv (perfect a)).injective (Fin.ext (Nat.add_right_cancel h))

def rawPosition (j : Fin (perfect a).size) (y : Number d) :=
  (profile a D d f c).V (names u j) y

def proxyPosition (z : Answers a U) (j : Fin (perfect a).size) :=
  proxy (perfect a) (policy α r a D d f c univ u) t (perfect a).size z j

def atPivot (i : I) (z : Answers a U) (j : Fin (perfect a).size) :=
  ∑ y, if rawPosition u j y ≤ r i ↔ proxyPosition u α r t z j ≤ r i then 0 else
    (L t).mass (policy α r a D d f c univ u) (full_scale a) (full_cap a) z j y

def testMass (i : I) (ν : ℕ) :=
  ∑ j with markNo a j = ν, ∑ z, atPivot u α r L t i z j

theorem testMass_nonneg (i : I) (ν : ℕ) : 0 ≤ testMass u α r L t i ν := by
  refine sum_nonneg fun j _ => sum_nonneg fun z _ => sum_nonneg fun y _ => ?_
  split
  · exact le_rfl
  exact (L t).W.nonneg _

theorem at_mark (i : I) (j : Fin (perfect a).size) :
    testMass u α r L t i (markNo a j) = ∑ z, atPivot u α r L t i z j := by
  simp [testMass,sum_filter,(markNo_injective a).eq_iff]

theorem pivot_loss (z : Answers a U) (j : Fin (perfect a).size) :
    (∑ i, |α i| * atPivot u α r L t i z j) = loss u α r L t z j := by
  simp only [atPivot,mul_sum]
  rw [sum_comm]
  change _ = ∑ y, (L t).mass (policy α r a D d f c univ u)
    (full_scale a) (full_cap a) z j y *
    mismatch α r (rawPosition u j y) (proxyPosition u α r t z j)
  refine sum_congr rfl fun y _ => ?_
  rw [mismatch,mul_sum]
  exact sum_congr rfl fun i _ => by split <;> simp [mul_comm]

theorem tests_loss :
    (∑ i, |α i| * ∑ ν ∈ Ico 1 (2^a), testMass u α r L t i ν) =
      ∑ z, ∑ j, loss u α r L t z j := by
  have he (i) : (∑ ν ∈ Ico 1 (2^a), testMass u α r L t i ν) =
      ∑ j, ∑ z, atPivot u α r L t i z j :=
    sum_fiberwise_of_maps_to (fun j _ => markNo_range j)
      (fun j => ∑ z, atPivot u α r L t i z j)
  simp_rw [he,mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Answers a U)))]
  exact sum_congr rfl fun j _ => by
    rw [sum_comm]
    exact sum_congr rfl fun z _ => pivot_loss u α r L t z j

variable {J : Type} [Fintype J] (v : J → Full a D d f c)
    (M : ∀ j, Tables (v j) C U hU) (w : J → Fin (perfect a).size → Number d → ℝ)
    (σ : J → ℝ)

/-- The same incidence list can be charged at all source tuples with
one header. Each tuple has its own single-mark marginals. -/
theorem tests_charge (he : ∀ j, InBounds (v j)) (hd : d+10 ≤ U) (hn : D^4 ≤ U)
    (hw : ∀ j t i y, (M j t).W.mass ((M j t).single i y (blank _ _ _)) = w j i y)
    (hp : ∀ j, 0 ≤ σ j) (ht : ∀ j i, ∑ y, w j i y = σ j)
    (error : Seed U hU → I → ℝ)
    (hb : ∀ t i, error t i ≤ ∑ j, ∑ ν ∈ Ico 1 (2^a), testMass (v j) α r (M j) t i ν) :
    (∑ t, ∑ i, |α i| * error t i) ≤
      Fintype.card (Seed U hU) * (2 * (∑ j, σ j) * Grid.total α) := by
  calc
    _ ≤ ∑ t, ∑ j, ∑ z, ∑ k, loss (v j) α r (M j) t z k := by
      refine sum_le_sum fun t _ => ?_
      simp_rw [← tests_loss]
      rw [sum_comm (s := (univ : Finset J))]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb t i) (abs_nonneg _)
    _ ≤ _ := by
      rw [sum_comm,mul_sum, sum_mul, mul_sum]
      exact sum_le_sum fun j _ =>
        charge (v j) α r (M j) (he j) hd hn (w j) (hw j) (hp j) (ht j)

end
end IntervalSums.Comparison.Pivot.Band.Full
