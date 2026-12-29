/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateCodes
public import IntervalSums.GramEnumerateKeys
public import IntervalSums.GramEnumerateVisible

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable alphabets of the original sparse physical rows

A zero request budget has no descriptor choices. For positive budgets
enumerate exactly the descriptor and transcript fibers of each key.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band Comparison.Pivot

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {a D d f s b U : ℕ} (c : Cell)

def singleton (K : Key a) (D d f : ℕ) (hk : K.card ≤ 0) : Fintype (Data a D d f c K) := by
  have he : (perfect a).kept K = ∅ := by
    simp [Search.Requests.kept,card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)]
  have hem (i : (perfect a).kept K) : False := by
    obtain ⟨i,this⟩ := i
    rw [he] at this
    exact notMem_empty _ this
  let v : Names a D f K := fun i => (hem i).elim
  have hv : valid c K d (.leaf 0) (.leaf 0) v := by
    refine ⟨?_,fun i => (hem i).elim,fun i => (hem i).elim,fun i => (hem i).elim⟩
    rw [retained_eq,he,card_empty]
    exact ⟨rfl,trivial,trivial,fun _ => SplitLevel.zero ..⟩
  letI := equality c K D d f
  exact Fintype.ofList [make c K _ _ v hv] (fun g =>
    List.mem_singleton.mpr (Subtype.ext (funext fun i => (hem i).elim)))

def descriptors (K : Enumerate.Keys.Key (perfect a).size s)
    (D d f b : ℕ) (hD : 0 < D) (hb : 0 < s → 2^a ≤ s*2^b) :
    Fintype (Data a D d f c K.val) :=
  if hs : 0 < s then
    alphabet c K.val D d f (picks s b) b
      ((perfect a).kept_bound K.val (perfect_height a).le K.property hs (hb hs))
      (Nat.mul_pos hs (by omega)) hD
      ((hb hs).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))))
  else singleton c K.val D d f (K.property.trans (Nat.le_of_not_gt hs))

def rowFintype (a D d f s b U : ℕ) (hD : 0 < D) (hb : 0 < s → 2^a ≤ s*2^b) :
    Fintype (Row a D d f c.real s b U) := by
  letI := Enumerate.Keys.alphabet (perfect a).size s
  letI : ∀ K : Enumerate.Keys.Key (perfect a).size s, Fintype
      (Data a D d f c K.val × ↥(visible (perfect a) s b U K.val)) := fun K => by
    letI := descriptors c K D d f b hD hb
    letI := Enumerate.Walks.alphabet (perfect a) s b U K.val
    infer_instance
  infer_instance

def fullRows (a D d f U : ℕ) (hD : 0 < D) :
    Fintype (Row a D d f c.real (2^a) 0 U) := by
  letI := Enumerate.Keys.alphabet (perfect a).size (2^a)
  letI : ∀ K : Enumerate.Keys.Key (perfect a).size (2^a), Fintype
      (Data a D d f c K.val × ↥(visible (perfect a) (2^a) 0 U K.val)) := fun K => by
    letI := full c K.val D d f hD
    letI := Enumerate.Walks.alphabet (perfect a) (2^a) 0 U K.val
    infer_instance
  infer_instance

def rowEq (a D d f s b U : ℕ) : DecidableEq (Row a D d f c.real s b U) := by
  letI : ∀ K : Enumerate.Keys.Key (perfect a).size s, DecidableEq
      (Data a D d f c K.val × ↥(visible (perfect a) s b U K.val)) := fun K => by
    letI := equality c K.val D d f
    letI := Enumerate.Walks.equality (perfect a).size (walks s b) (Comparison.steps U)
    infer_instance
  infer_instance

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
