/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedLoss
public import IntervalSums.SignedProduct
public import IntervalSums.SourcePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Nonnegative tests of whole physical reply vectors

The policy is chosen after the raw records. A complete answer event
is a union of marked events, or a single empty event if there are no
interior pivots. Products are taken within one input before averaging.
-/
namespace IntervalSums.Signed.Observable
open Finset Classical
noncomputable section

variable {Ω C X : Type} [Fintype Ω] {M : Ω → C → ℝ}

/-- It suffices to observe the nonempty fibres. The observation
alphabet itself need not be finite. -/
theorem of_fibres (x : Ω → X)
    (h : ∀ i, Observable M (fun j => if x j = x i then 1 else 0))
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i) (he : ∀ i j, x i = x j → f i = f j) :
    Observable M f := by
  let I := univ.image x
  have ht (y : I) := (mem_image.mp y.property).choose_spec
  let i (y : I) := (mem_image.mp y.property).choose
  have hx (y : I) : x (i y) = y.val := (ht y).2
  have hf' : f = fun j => ∑ y : I, f (i y) * (if x j = x (i y) then 1 else 0) := by
    funext j
    let r : I := ⟨x j,mem_image_of_mem x (mem_univ _)⟩
    rw [sum_eq_single_of_mem r (mem_univ _)]
    · rw [if_pos (hx r).symm,mul_one,he j (i r) (hx r).symm]
    intro y _ hne
    rw [if_neg (fun eq => hne (Subtype.ext ((hx y).symm.trans eq.symm))),mul_zero]
  rw [hf']
  exact Observable.sum _ fun y => (h (i y)).scale (hf _)

end
end IntervalSums.Signed.Observable

namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision.Witness Comparison Comparison.Pivot
  Comparison.Pivot.Band Signed
noncomputable section

set_option synthInstance.maxSize 4096
attribute [local instance] Policy.fin

variable {m M : ℕ} {d : Fin (IntervalSums.Full.cap m)} {Ω : Type} [Fintype Ω]

local notation "a" => m-d.val/2

abbrev RawColumns (d : Fin (IntervalSums.Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  Indexed.RawCode (profile (m-d.val/2) (D M d.val) H.d H.f H.c)
    (admitPaths (m-d.val/2) (D M d.val) H.d H.f H.c) (2^(m-d.val/2)) 0 (U M d.val) 2

variable (A : Origin M Ω d) (p : Policy)

def rawRecord (ω : Ω) : RawColumns d M A.H → ℝ :=
  (A.W ω).jointEntry (A.hz ω) (2^a) 0 2 A.seed

omit [Fintype Ω] in
theorem rawRecord_nonneg (ω : Ω) (c : RawColumns d M A.H) :
    0 ≤ A.rawRecord ω c := ((A.W ω).feasible_joint (A.hz ω) (2^a) 0 2 A.seed).nonneg c

def answerPair (ω : Ω) :=
  ((A.W ω).full (A.hz ω),(A.W ω).reply (A.hz ω) p.α p.u A.seed)

omit [Fintype Ω] in
theorem vector_of_answer {ω ν : Ω} (he : A.answerPair p ω = A.answerPair p ν) :
    A.vector p ω = A.vector p ν := by
  obtain ⟨hv,hu⟩ := Prod.mk.inj he
  unfold vector decoded
  rw [hv,hu]

set_option maxHeartbeats 600000 in
theorem answer_event (ω : Ω) :
    Observable A.rawRecord (fun ν => if A.answerPair p ν = A.answerPair p ω then 1 else 0) := by
  let v := (A.W ω).full (A.hz ω)
  let u := (A.W ω).reply (A.hz ω) p.α p.u A.seed
  by_cases hp : Nonempty (Fin (perfect a).size)
  · let i := hp.some
    let j (y : Number A.H.d) :=
      Signed.Source.marked p.α p.u v A.seed u i y 2
    have hh : (fun ν => if A.answerPair p ν = A.answerPair p ω then (1:ℝ) else 0) =
        fun ν => ∑ y, A.rawRecord ν (j y) := by
      funext ν
      simp only [rawRecord,j,Signed.Source.marked_entry _ _ _ _ _ _ _ _ _ (le_refl 2)]
      simp [answerPair,v,u,ite_and]
      by_cases h : (A.W ω).reply (A.hz ω) p.α p.u A.seed =
          (A.W ν).reply (A.hz ν) p.α p.u A.seed
      · simp only [h,if_true]
      simp only [if_neg h,if_neg (Ne.symm h)]
    rw [hh]
    exact Observable.sum _ fun y => Observable.entry A.rawRecord (j y)
  letI : IsEmpty (Fin (perfect a).size) := not_nonempty_iff.mp hp
  have he (ν : Ω) : u = (A.W ν).reply (A.hz ν) p.α p.u A.seed := by
    funext j
    exact isEmptyElim j.1.1
  let e := (Indexed.RawCode.blank (perfect a) 2 A.H.d
      (LeafName (perfect a).size (D M d.val) A.H.f),
    Indexed.pack (2^a) 0 (U M d.val) univ v (Flow.Transcript.blank _ _ _))
  have hh : (fun ν => if A.answerPair p ν = A.answerPair p ω then (1:ℝ) else 0) =
      fun ν => A.rawRecord ν e := by
    funext ν
    unfold e
    rw [rawRecord,Signed.Source.empty_entry _ _ _ _ (full_cap a)]
    simp [answerPair,v,← he,u]
  rw [hh]
  exact Observable.entry A.rawRecord e

variable {K : Type} [Fintype K] {k : K → Fin (IntervalSums.Full.cap m)}
  (B : ∀ b, Origin M Ω (k b))

def rawProduct (ω : Ω) (e : ∀ b, RawColumns (k b) M (B b).H) :=
  ∏ b, (B b).rawRecord ω (e b)

omit [Fintype Ω] in
theorem rawProduct_nonneg (ω : Ω) (e : ∀ b, RawColumns (k b) M (B b).H) :
    0 ≤ rawProduct B ω e :=
  prod_nonneg fun b _ => (B b).rawRecord_nonneg ω _

theorem joint_test (q : K → Policy) (f : Ω → ℝ)
    (hf : ∀ ω, 0 ≤ f ω)
    (he : ∀ ω ν, (∀ b, (B b).vector (q b) ω = (B b).vector (q b) ν) → f ω = f ν) :
    Observable (rawProduct B) f := by
  let R (ω : Ω) := fun b => (B b).answerPair (q b) ω
  apply Observable.of_fibres R _ f hf
  · exact fun ω ν h => he ω ν fun b => (B b).vector_of_answer (q b) (congrFun h b)
  intro ω
  letI (ν : Ω) : Decidable (R ν = R ω) := Classical.propDecidable _
  have hh : (fun ν => if R ν = R ω then (1:ℝ) else 0) =
      fun ν => ∏ b, if R ν b = R ω b then (1:ℝ) else 0 := by
    funext ν
    by_cases h : R ν = R ω
    · simp [h]
    obtain ⟨b,hb⟩ := Function.ne_iff.mp h
    rw [if_neg h,prod_eq_zero (mem_univ b) (if_neg hb)]
  apply (congrArg (Observable (rawProduct B)) hh).mpr
  exact Observable.product (fun b => (B b).rawRecord)
    (fun b ν => if R ν b = R ω b then 1 else 0)
    (fun b => (B b).answer_event (q b) ω)

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
