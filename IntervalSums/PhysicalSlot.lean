/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointCatalogue
public import IntervalSums.SignedSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Active and unused occurrences in a physical table

An occurrence is given its records before choosing any objective.
A read of those records can depend on the objective. Zero capacities
use the empty request, for which the physical catalogue has an entry
even without a complete subdivision.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Labels.Multi Labels.Multi.Joint Anchor Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Pivot.Band.Indexed Flow.Transcript
noncomputable section

set_option synthInstance.maxSize 2048

variable {Ω C X : Type}

structure Reading (v : Ω → Option C → ℝ) (X : Type) where
  V : Space (Option C)
  R : Experiment X (Option C)
  weight : Ω → ℝ
  value : Ω → X → ℝ
  zero : ∀ ω, v ω none = 0
  feasible : ∀ ω, Feasible V (v ω)
  reads : Reads V R
  fixed : ∀ ω, R.Deterministic (v ω) (weight ω) (value ω)

def unused (c : C) (_ : Ω) (z : Option C) : ℝ := if z = some c then 1 else 0

def inactive (c : C) (ord : X → X → Prop) : Reading (unused (Ω := Ω) c) X where
  V := ⊤
  R := {
    ord := ord
    allows K := K = ∅
    Ω _ := Unit
    finite _ := inferInstance
    code _ _ := some c
    factor _ _ := 1
    pos _ _ := zero_le_one
    value _ _ _ := 0 }
  weight _ := 1
  value _ _ := 0
  zero _ := by simp [unused]
  feasible _ := ⟨fun _ => ite_nonneg zero_le_one le_rfl,Submodule.mem_top⟩
  reads := by
    intro w hw
    refine ⟨hw.nonneg,?_,?_⟩
    · intro K J _ hk hj f _
      change K = ∅ at hk
      change J = ∅ at hj
      rw [hk,hj]
    intro K hk _ _ i hi
    change K = ∅ at hk
    simp [hk] at hi
  fixed := by
    intro ω K _ f _
    simp [Experiment.mean,unused]

variable {a P k : ℕ} (B : Allocation a) (H : PhysicalHeader)

def emptyRow (P k : ℕ) : B.PhysicalRow P k H := by
  let T := perfect a
  have he : T.kept ∅ = ∅ := by simp [Search.Requests.kept]
  have em (i : T.kept ∅) : False := by
    obtain ⟨i,hh⟩ := i
    rw [he] at hh
    exact notMem_empty _ hh
  let g : T.kept ∅ → LeafName T.size (D P k) H.f := fun _ => default
  have hv : ((header a (D P k) H.d H.f H.c).admissible a T).accept ∅ g := by
    apply Cells.Naming.of_forest _ _ (l := .leaf 0) (r := .leaf 0) trivial trivial
      (show 0 + 0 ≤ 2^a from Nat.zero_le _)
    have h₀ : (pathsOf (header a (D P k) H.d H.f H.c).path ∅ g).length = 0 := by
      simp [pathsOf,he]
    rw [List.eq_nil_of_length_eq_zero h₀]
    exact List.nil_sublist _
  refine ⟨⟨∅,by simp⟩,⟨g,hv,?_,?_⟩,⟨blank _ _ _,?_⟩⟩
  · intro i
    exact (em i).elim
  · intro i
    exact (em i).elim
  simp only [visible, Finset.mem_filter]
  refine ⟨?_,fun _ _ => rfl⟩
  apply Batch.Budget.sparse_member (fun _ => 0) (by simp) (by simp)
  · intro i hi
    simp [Batch.Budget.active] at hi
  · intros
    rfl

variable {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P k) a H.d H.f (perfect a).size (g ω) H.c)
    (hz : ∀ ω, Monotone (z ω))
    (t : Seed (U P k) (pos_U P k))

def physical (ω : Ω) : Option (B.PhysicalRow P k H) → ℝ :=
  compress ((W ω).rows (hz ω) B.selected B.excess t)

def active (hb : 0 < B.selected) {J : Finset (Fin (perfect a).size)}
    (E : Observation J B.selected B.excess (U P k)
      ((header a (D P k) H.d H.f H.c).Data a (x := perfect a)))
    (hj : J.card ≤ B.selected) {I : Type} [Fintype I] (α u : I → ℝ) :
    Reading (physical B H W hz t) (Fin (perfect a).size) where
  V := space ((profile a (D P k) H.d H.f H.c).forget (admitPaths a (D P k) H.d H.f H.c))
    B.selected B.excess (U P k)
  R := searchRead _ (admitPaths a (D P k) H.d H.f H.c) t (perfect_scale B hb)
    ((profile a (D P k) H.d H.f H.c).charges α u) (fun _ => u) E
  weight ω := (W ω).earlyWeight (hz ω) E ((W ω).reply (hz ω) α u t)
  value ω := (W ω).decoded (hz ω) α u t ((W ω).reply (hz ω) α u t)
  zero _ := rfl
  feasible ω := by
    have e := equations _ _ ((W ω).usesForget (hz ω) B.selected B.excess t)
    exact ⟨e.nonneg,e.linear⟩
  reads := reads _ _ _ _ _ _ _ hj
  fixed ω := (W ω).search_deterministic (hz ω) t (perfect_scale B hb) E α u hj

end
end IntervalSums.Upper.NamedKey
