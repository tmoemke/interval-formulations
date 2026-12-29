/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One simultaneous probe for all grid lists and the raw panel

Assemble source-specific threshold systems into the joint test for a
tuple. The restriction of a neighboring request to one source uses
only the neighboring marks of that source. An occurrence reserved for
earlier observations can take the empty list without losing its weight.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Labels.Multi.Joint
noncomputable section

set_option synthInstance.maxSize 2048

structure Input {X : Type} (ord : X → X → Prop) (allows : Finset X → Prop) where
  I : Type
  finite : Fintype I
  q : I → ℕ
  tests : Thresholds ord q
  fits : Fits tests allows

attribute [instance] Input.finite

namespace Input

variable {X : Type} {ord : X → X → Prop} {allows : Finset X → Prop}

def empty (he : allows ∅) : Input ord allows where
  I := Empty
  finite := inferInstance
  q := fun _ => 1
  tests := ⟨fun _ => Nat.one_pos,fun i => i.elim,fun i => i.elim,fun i => i.elim⟩
  fits := by
    intro y K hk
    have hc := (card_le_card hk).trans (TestSystem.neighbors_card _ _)
    have hz : K = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using hc))
    exact hz ▸ he

def raw {I : Type} [Fintype I] {q : I → ℕ} (T : Thresholds ord q)
    (h : Fintype.card I ≤ 4) : Input ord (Panel.allows 8) where
  I := I
  finite := inferInstance
  q := q
  tests := T
  fits _ _ hk := (card_le_card hk).trans ((T.tests.neighbors_card _).trans (by omega))

def grid {a q t l s : ℕ} {I : Type} [Fintype I] (G : Grid a q l)
    (cut : I → ℝ) (hc : 2 * Fintype.card I ≤ capacity q t l)
    (hs : min (q / 2^l) (capacity q t l) ≤ s) :
    Input (Comparison.Pivot.Band.perfect a).leftOf (fun K => K.card ≤ s) where
  I := I
  finite := inferInstance
  q := fun _ => q / 2^l
  tests := G.tests cut
  fits y K hk := (G.fits cut hc y K hk).trans hs

end Input

variable {n m P r : ℕ} {Ω : Type} {F : AllocationFamily m} {H : PhysicalHeaders m}
    {A : LocalData n P r Ω F H} (D : A.Query)
    (U : Input A.ord (Panel.allows 8))
    (V : ∀ i, Input (D i).R.ord (D i).R.allows)

abbrev Slots := U.I ⊕ Σ i, (V i).I

def resolution : Slots D U V → ℕ
  | .inl j => U.q j
  | .inr ⟨i,j⟩ => (V i).q j

def tests : Thresholds (A.experimentOf D).ord (resolution D U V) where
  positive
    | .inl j => U.tests.positive j
    | .inr ⟨i,j⟩ => (V i).tests.positive j
  key
    | .inl j,k,hk,hu => .inl (U.tests.key j k hk hu)
    | .inr ⟨i,j⟩,k,hk,hu => .inr ⟨i,(V i).tests.key j k hk hu⟩
  ordered
    | .inl j,k,hk,hu => U.tests.ordered j k hk hu
    | .inr ⟨i,j⟩,k,hk,hu => Within.source i _ _ ((V i).tests.ordered j k hk hu)
  cut
    | .inl j => U.tests.cut j
    | .inr ⟨i,j⟩ => (V i).tests.cut j

theorem raw_keys (u : Cut (resolution D U V)) {p : A.Q}
    (h : .inl p ∈ (tests D U V).tests.keys u) :
    p ∈ U.tests.tests.keys (fun j => u (.inl j)) := by
  obtain ⟨j,hj⟩ := TestSystem.mem_keys _ |>.mp h
  rcases j with j|⟨i,j⟩
  · apply (TestSystem.mem_keys _).mpr
    refine ⟨j,?_⟩
    simp only [Thresholds.tests,Thresholds.read,tests,resolution] at hj ⊢
    split at hj <;> simp_all
  simp only [Thresholds.tests,Thresholds.read,tests] at hj
  split at hj <;> simp at hj

theorem source_keys (u : Cut (resolution D U V)) {i : Source m}
    {p : LocalData.Request i} (h : .inr ⟨i,p⟩ ∈ (tests D U V).tests.keys u) :
    p ∈ (V i).tests.tests.keys (fun j => u (.inr ⟨i,j⟩)) := by
  obtain ⟨j,hj⟩ := TestSystem.mem_keys _ |>.mp h
  rcases j with j|⟨i',j⟩
  · simp only [Thresholds.tests,Thresholds.read,tests] at hj
    split at hj <;> simp at hj
  simp only [Thresholds.tests,Thresholds.read,tests,resolution] at hj
  split at hj
  · rename_i hu
    have he := Sum.inr.inj (Option.some.inj hj)
    have hii := (Sigma.mk.inj he).1
    subst i'
    apply (TestSystem.mem_keys _).mpr
    refine ⟨j,?_⟩
    simp only [Thresholds.tests,Thresholds.read,dif_pos hu]
    exact congrArg some (sigma_mk_injective he)
  contradiction

private theorem cases_neighbors {X I : Type} [Fintype I] {q : I → ℕ}
    {T : TestSystem X ℝ q} {y : Label q} {p : X} (h : p ∈ T.neighbors y) :
    p ∈ T.keys (fun i => (y i).castSucc) ∨ p ∈ T.keys (fun i => (y i).succ) :=
  mem_union.mp h

private theorem join_neighbors {X I : Type} [Fintype I] {q : I → ℕ}
    {T : TestSystem X ℝ q} {y : Label q} {p : X} :
    (p ∈ T.keys (fun i => (y i).castSucc) ∨ p ∈ T.keys (fun i => (y i).succ)) →
    p ∈ T.neighbors y := mem_union.mpr

theorem fits : Fits (tests D U V) (A.experimentOf D).allows := by
  intro y K hk
  constructor
  · apply U.fits (fun j => y (.inl j))
    intro p hp
    apply join_neighbors
    rcases cases_neighbors (hk (mem_toLeft.mp hp)) with h|h
    · exact Or.inl (raw_keys D U V (fun j => (y j).castSucc) h)
    exact Or.inr (raw_keys D U V (fun j => (y j).succ) h)
  intro i
  apply (V i).fits (fun j => y (.inr ⟨i,j⟩))
  intro p hp
  apply join_neighbors
  rcases cases_neighbors (hk (mem_toRight.mp (mem_fiber.mp hp))) with h|h
  · exact Or.inl (source_keys D U V (fun j => (y j).castSucc) h)
  exact Or.inr (source_keys D U V (fun j => (y j).succ) h)

def probe : A.Probe where
  D := D
  I := Slots D U V
  finite := inferInstance
  q := resolution D U V
  T := tests D U V
  fit := fits D U V

private theorem max_eq {X : Type} [LinearOrder X] {u v : Finset X}
    (hu : u.Nonempty) (hv : v.Nonempty) (h : u = v) : u.max' hu = v.max' hv := by
  subst v
  rfl

theorem raw_label (ω : Ω) (j : U.I) :
    (probe D U V).labels ω (.inl j) =
      U.tests.labelOf (fun k => A.read k (A.raw ω k)) j := by
  have he : (tests D U V).hits (A.values D ω) (.inl j) =
      U.tests.hits (fun k => A.read k (A.raw ω k)) j := by
    ext x
    simp only [Thresholds.hits,mem_filter,Thresholds.value,Thresholds.read,
      tests,resolution,LocalData.values]
    split_ifs <;> rfl
  change (tests D U V).labelOf (A.values D ω) (.inl j) = _
  apply Fin.ext
  simp only [Thresholds.labelOf]
  apply congrArg Fin.val
  exact max_eq _ _ he

theorem source_label (ω : Ω) (i : Source m) (j : (V i).I) :
    (probe D U V).labels ω (.inr ⟨i,j⟩) =
      (V i).tests.labelOf ((D i).value ω) j := by
  have he : (tests D U V).hits (A.values D ω) (.inr ⟨i,j⟩) =
      (V i).tests.hits ((D i).value ω) j := by
    ext x
    simp only [Thresholds.hits,mem_filter,Thresholds.value,Thresholds.read,
      tests,resolution,LocalData.values]
    split_ifs <;> rfl
  change (tests D U V).labelOf (A.values D ω) (.inr ⟨i,j⟩) = _
  apply Fin.ext
  simp only [Thresholds.labelOf]
  apply congrArg Fin.val
  exact max_eq _ _ he

end
end IntervalSums.Upper.NamedKey.GridFit
