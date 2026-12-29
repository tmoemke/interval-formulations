/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFitPhysical
public import IntervalSums.SamplingLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two-child list draw on an actual grid

Compute all three lists by one simultaneous threshold test. The cut of
a copied address is unchanged. After the incoming list is deleted the
entire outgoing answer depends only on the children and the fixed proxy
vector. The child names and random injections have disappeared.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Flow Comparison.Pivot.Band
noncomputable section

variable {a q t l : ℕ} {X I C : Type}

def point (G : Grid a q l) (x : Fin (perfect a).size → ℝ) (u : ℝ) : Fin (q / 2^l) :=
  (G.tests (fun _ : Unit => u)).labelOf x ()

theorem slot (G : Grid a q l) (x : Fin (perfect a).size → ℝ) (u : I → ℝ) (i : I) :
    (G.tests u).labelOf x i = point G x (u i) := by
  have he : (G.tests u).hits x i = (G.tests (fun _ : Unit => u i)).hits x () := by
    ext j
    simp only [Labels.Multi.Thresholds.hits,mem_filter,Labels.Multi.Thresholds.value,
      Labels.Multi.Thresholds.read,Grid.tests]
  apply Fin.ext
  simp only [point,Labels.Multi.Thresholds.labelOf]
  apply congrArg Fin.val
  exact (show ∀ {s t : Finset (Fin (q / 2^l + 1))}, s = t → ∀ hs ht, s.max' hs = t.max' ht
    from fun {_ _} h => by cases h; intros; rfl) he _ _

abbrev Child (q t l : ℕ) (_ : Bool) := Fin (slots q (t+1) l)
abbrev Place (q t l : ℕ) := Σ b, Child q t l b

structure Draw (X I C : Type) (q t l : ℕ) where
  sel : I ↪ Place q t l
  kids : Place q t l → X
  fresh : C → X

namespace Draw
variable (G : Grid a q l) (x : Fin (perfect a).size → ℝ) (cut : X → ℝ)
    (u : (I ⊕ C) ≃ Fin (slots q t l)) (d : Draw X I C q t l)

def parent := Sum.elim (d.kids ∘ d.sel) d.fresh

def atChild (p : Place q t l) : Lists q t l :=
  if p.1 then .inr (.inr p.2) else .inr (.inl p.2)

def addresses : Lists q t l → X
  | .inl i => d.parent (u.symm i)
  | .inr (.inl j) => d.kids ⟨false,j⟩
  | .inr (.inr j) => d.kids ⟨true,j⟩

def labels := (G.tests (cut ∘ d.addresses u)).labelOf x

def code (b : X) := (b,point G x (cut b))

def incoming (i : I ⊕ C) := (d.parent i,d.labels G x cut u (.inl (u i)))

def outgoing (p : Place q t l) := (d.kids p,d.labels G x cut u (atChild p))

theorem input : d.incoming G x cut u = code G x cut ∘ d.parent := by
  funext i
  simp [incoming,code,labels,slot,addresses]

theorem output : d.outgoing G x cut u = code G x cut ∘ d.kids := by
  funext p
  rcases p with ⟨b,j⟩
  cases b <;> simp [outgoing,code,labels,slot,atChild,addresses]

theorem tied (i : I) :
    d.incoming G x cut u (.inl i) = d.outgoing G x cut u (d.sel i) := by
  rw [input,output]
  rfl

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ b, Nonempty (I ↪ Child q t l b)]
    (μ : Law Bool) (v : Bool → Law X)

def experiment (q t l : ℕ) [∀ b, Nonempty (I ↪ Child q t l b)] :
    Law (Draw X I C q t l) :=
  Sample.joint (Child q t l) μ v (fun e z y => Law.pure ⟨e,z,y⟩)

theorem parent_law [Fintype X] (hv : ∀ b, (v b).Normal)
    (f : (I ⊕ C → X × Fin (q / 2^l)) → ℝ) :
    (experiment μ v q t l).avg (fun w => f (w.incoming G x cut u)) =
      (((μ.bind v).map (code G x cut)).iid (I ⊕ C)).avg f := by
  simp only [experiment,Sample.joint,Law.bind_avg,Law.pure_avg,input,parent]
  exact Sample.parent_product (Child q t l) μ v hv (fun z => f (code G x cut ∘ z))

theorem deletion {R : Type} (keep : (Place q t l → X × Fin (q / 2^l)) → R)
    (hμ : μ.Normal) (hv : ∀ b, (v b).Normal)
    (f : (I ↪ Place q t l) → R → ℝ) :
    (experiment μ v q t l).avg (fun w => f w.sel (keep (w.outgoing G x cut u))) =
      (Sample.selections (Child q t l) I μ).avg fun e =>
        (Sample.children (Child q t l) v).avg fun z => f e (keep (code G x cut ∘ z)) := by
  have hn : ((μ.bind v).iid C).Normal := Law.iid_normal _ (Law.bind_normal hμ hv)
  simp only [experiment,Sample.joint,Law.bind_avg,Law.pure_avg,output,Law.avg_const _ hn]

theorem child_law [Fintype X] (hμ : μ.Normal) (hv : ∀ b, (v b).Normal) (b : Bool)
    (f : (Child q t l b → X × Fin (q / 2^l)) → ℝ) :
    (experiment μ v q t l (I := I) (C := C)).avg
      (fun w => f (fun j => w.outgoing G x cut u ⟨b,j⟩)) =
        (((v b).map (code G x cut)).iid (Child q t l b)).avg f := by
  let pick : Child q t l b ↪ Place q t l :=
    ⟨fun j => ⟨b,j⟩,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  let z := (Sample.children (Child q t l) v).map fun w => w ∘ pick
  have he (g : (Child q t l b → X) → ℝ) :
      z.avg g = ((v b).iid (Child q t l b)).avg g := by
    refine Law.eq_independent z (fun _ => v b) ?_ g
    intro k
    exact Law.independent_select (fun s : Place q t l => v s.1) (fun s => hv s.1) pick k
  have hn := Sample.selections_normal (Child q t l) (I := I) hμ
  refine (deletion G x cut u μ v (fun y => fun j => y (pick j)) hμ hv
    (fun _ y => f y)).trans ?_
  rw [Law.avg_const _ hn]
  exact he (fun w => f (code G x cut ∘ w))

end Draw
end
end IntervalSums.Upper.NamedKey.GridFit
