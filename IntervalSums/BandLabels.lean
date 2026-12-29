/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandTable
public import IntervalSums.BandOrder
public import IntervalSums.PivotBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joint threshold labels with partial descriptors

Each slot reads an increasing subsequence of marks and tests their real
proxy positions against its own cut. To prove monotonicity of consecutive
tests only the two marks in that request need to be ordered. The labels
therefore have a joint law even if no request can see all descriptors.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Anchor.Search Requests Flow Flow.Transcript Labels
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C I : Type} {q : I → ℕ}

structure Thresholds (x : Requests) (q : I → ℕ) where
  positive : ∀ i, 0 < q i
  key : ∀ i, ∀ j : ℕ, 0 < j → j < q i → Fin x.size
  ordered : ∀ i j (hj : 0 < j) (hu : j+1 < q i),
    x.leftOf (key i j hj (Nat.lt_of_succ_lt hu)) (key i (j+1) (Nat.succ_pos _) hu)
  cut : I → ℝ

namespace Thresholds
variable (T : Thresholds x q)

def read (i : I) (j : Fin (q i+1)) :=
  if h : 0 < j.val ∧ j.val < q i then some (T.key i j.val h.1 h.2) else none

def value (i : I) (j : Fin (q i+1)) (y : Fin x.size → ℝ) : ℝ :=
  if j.val = 0 then 1 else
    match T.read i j with
    | none => 0
    | some p => if y p ≤ T.cut i then 1 else 0

def tests : TestSystem (Fin x.size) ℝ q where
  key := T.read
  value := T.value
  depends := by
    intro i j y z he
    unfold value
    cases h : T.read i j with
    | none => rfl
    | some p => simp only [he p h]

theorem next {K : Finset (Fin x.size)} (i : I) (j : Fin (q i)) (y : Fin x.size → ℝ)
    (ha : T.tests.stored K i j.castSucc) (hb : T.tests.stored K i j.succ)
    (hy : ∀ p ∈ K, ∀ r ∈ K, x.leftOf p r → y p ≤ y r) :
    T.value i j.succ y ≤ T.value i j.castSucc y := by
  have hj := j.isLt
  by_cases h0 : j.val = 0
  · simp [value,h0,read]
    split_ifs <;> simp
    split <;> simp
  by_cases h1 : j.val+1 < q i
  · have hpos : 0 < j.val := Nat.pos_of_ne_zero h0
    have hu := ha (T.key i j.val hpos hj) (by simp [tests,read,hpos,hj])
    have hv := hb (T.key i (j.val+1) (Nat.succ_pos _) h1) (by simp [tests,read,h1])
    have he := hy _ hu _ hv (T.ordered i j.val hpos h1)
    simp only [value,read,Fin.val_succ,Fin.val_castSucc,if_neg h0,if_neg (Nat.succ_ne_zero _),
      dif_pos (And.intro hpos hj),dif_pos (And.intro (Nat.succ_pos _) h1)]
    split
    · rename_i h
      rw [if_pos (he.trans h)]
    split <;> simp
  simp [value,read,h1,h0,hj,Nat.pos_of_ne_zero h0]
  split <;> simp

end Thresholds

def Sorted (x : Requests) (m s : ℕ) {D : Finset (Fin x.size) → Type}
    (P : ∀ K, D K → Fin x.size → Rule d) : Prop :=
  ∀ K : Finset (Fin x.size), K.card ≤ s → ∀ u, Ordered x m (x.kept K) (P K u)

variable {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    (L : Rows C x s b U D) (t : Seed U hU) (F : Scale x m a b s)
    (P : ∀ K, D K → Fin x.size → Rule d) (T : Thresholds x q)

theorem valid (hp : Local L P) (hs : Sorted x m s P) :
    T.tests.Valid (law L t F P hp) where
  first := by
    intro K hk z _ i _
    simp [Thresholds.tests,Thresholds.value]
  last := by
    intro K hk z _ i u _ he
    simp [Thresholds.tests,Thresholds.value,Thresholds.read,he,(T.positive i).ne']
  next := by
    intro K hk
    refine FiberLaw.supports (measures L t F P) K ?_
    intro u z _ i j ha hb
    refine T.next i j _ ha hb ?_
    intro r hr v hv hrv
    exact (hs K hk u).proxy_mono t F hk z r (x.subset_kept K hr) v (x.subset_kept K hv) hrv

/-- All empty-request descriptors contribute, including in an
unnormalized row with information already exposed. -/
def Rows.total : ℝ := ∑ u, L.W.mass (L.entry ∅ u (blank _ _ _))

theorem total_mass (hp : Local L P) :
    ((law L t F P hp).μ ∅).avg (fun _ => 1) = L.total := by
  refine (FiberLaw.avg (measures L t F P) ∅ (fun _ => 1)).trans ?_
  exact sum_congr rfl fun u _ => mass L t F P (by simp) u

/-- The probability of a joint tail uses one mark per slot. Nonnegative
atom masses are certified by two neighboring tests per slot. -/
theorem joint [Fintype I] (hp : Local L P) (hs : Sorted x m s P)
    (hcap : 2 * Fintype.card I ≤ s) :
    ∃ V : Law (Label q), moments V = T.tests.joint (law L t F P hp) ∧
      V.avg (fun _ => 1) = L.total := by
  obtain ⟨V,he,ht⟩ := T.tests.realize (valid L t F P T hp hs) hcap
  exact ⟨V,he,ht.trans (total_mass L t F P hp)⟩

end
end IntervalSums.Comparison.Pivot.Band
