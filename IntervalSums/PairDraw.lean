/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridChoices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Two active sources on one sampled list

The two grids may have different original resolutions and different
anchor cuts. They use the same address for both labels. In particular,
a copied slot retains the complete pair, even when the two estimates
come from a common description.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Draw
open Classical Flow Comparison.Pivot.Band
noncomputable section

variable {a a' q t l : ℕ} {X I C : Type}

abbrev PairMarked (X : Type) (q l : ℕ) := X × Fin (q / 2^l) × Fin (q / 2^l)

structure PairRecord (X I C : Type) (q t l : ℕ) where
  sel : I ↪ Place q t l
  source : I ⊕ C → PairMarked X q l
  children : Place q t l → PairMarked X q l

instance [Fintype X] [Fintype I] [Fintype C] : Fintype (Draw X I C q t l) :=
  Fintype.ofInjective (fun d => (d.sel,d.kids,d.fresh)) (by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    simpa using h)

instance [Fintype X] [Fintype I] [Fintype C] : Fintype (PairRecord X I C q t l) :=
  Fintype.ofInjective (fun d => (d.sel,d.source,d.children)) (by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    simpa using h)

variable (G : Grid a q l) (G' : Grid a' q l)
    (x : Fin (perfect a).size → ℝ) (x' : Fin (perfect a').size → ℝ)
    (cut cut' : X → ℝ)
    (u : (I ⊕ C) ≃ Fin (slots q t l)) (d : Draw X I C q t l)

def pairRecord (y z : Lists q t l → Fin (q / 2^l)) : PairRecord X I C q t l :=
  ⟨d.sel,fun i => (d.parent i,y (.inl (u i)),z (.inl (u i))),
    fun j => (d.kids j,y (atChild j),z (atChild j))⟩

def pairCode (b : X) : PairMarked X q l := (b,point G x (cut b),point G' x' (cut' b))

def pairTruth : PairRecord X I C q t l :=
  pairRecord u d (d.labels G x cut u) (d.labels G' x' cut' u)

theorem pair_input :
    (pairTruth G G' x x' cut cut' u d).source = pairCode G G' x x' cut cut' ∘ d.parent := by
  funext i
  simp [pairTruth,pairRecord,pairCode,labels,slot,addresses]

theorem pair_output :
    (pairTruth G G' x x' cut cut' u d).children = pairCode G G' x x' cut cut' ∘ d.kids := by
  funext p
  rcases p with ⟨b,j⟩
  cases b <;> simp [pairTruth,pairRecord,pairCode,labels,slot,atChild,addresses]

theorem pair_tied (i : I) :
    (pairTruth G G' x x' cut cut' u d).source (.inl i) =
      (pairTruth G G' x x' cut cut' u d).children (d.sel i) := by
  rw [pair_input,pair_output]
  rfl

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ b, Nonempty (I ↪ Child q t l b)]
    (μ : Law Bool) (v : Bool → Law X)

theorem experiment_normal (q t l : ℕ) [∀ b, Nonempty (I ↪ Child q t l b)]
    (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) :
    (experiment μ v q t l (I := I) (C := C)).Normal := by
  apply Sample.joint_normal _ _ _ _ hμ hv
  intro e z y
  simp [Law.Normal]

theorem pair_parent_law [Fintype X] (hv : ∀ b, (v b).Normal)
    (f : (I ⊕ C → PairMarked X q l) → ℝ) :
    (experiment μ v q t l).avg (fun w => f (pairTruth G G' x x' cut cut' u w).source) =
      (((μ.bind v).map (pairCode G G' x x' cut cut')).iid (I ⊕ C)).avg f := by
  simp only [experiment,Sample.joint,Law.bind_avg,Law.pure_avg,pair_input,parent]
  exact Sample.parent_product (Child q t l) μ v hv
    (fun z => f (pairCode G G' x x' cut cut' ∘ z))

theorem pair_deletion {R : Type} (keep : (Place q t l → PairMarked X q l) → R)
    (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) (f : (I ↪ Place q t l) → R → ℝ) :
    (experiment μ v q t l).avg
      (fun w => f w.sel (keep (pairTruth G G' x x' cut cut' u w).children)) =
      (Sample.selections (Child q t l) I μ).avg fun e =>
        (Sample.children (Child q t l) v).avg fun z =>
          f e (keep (pairCode G G' x x' cut cut' ∘ z)) := by
  have hn : ((μ.bind v).iid C).Normal := Law.iid_normal _ (Law.bind_normal hμ hv)
  simp only [experiment,Sample.joint,Law.bind_avg,Law.pure_avg,pair_output,Law.avg_const _ hn]

theorem pair_child_law [Fintype X] (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) (b : Bool)
    (f : (Child q t l b → PairMarked X q l) → ℝ) :
    (experiment μ v q t l).avg
      (fun w => f (fun j => (pairTruth G G' x x' cut cut' u w).children ⟨b,j⟩)) =
        (((v b).map (pairCode G G' x x' cut cut')).iid (Child q t l b)).avg f := by
  have hh := child_law G x cut u μ v hμ hv b
    (fun z => f (fun j => pairCode G G' x x' cut cut' (z j).1))
  simp only [output,Function.comp_apply,code] at hh
  simp only [pair_output,Function.comp_apply]
  exact hh

end
end IntervalSums.Upper.NamedKey.GridFit.Draw
