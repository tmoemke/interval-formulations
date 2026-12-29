/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SamplingCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Label laws after deletion

The law of a labeled list is exchangeable as soon as the address law is
a product and the label kernel respects permutations. At a start only one
label is possible for each address. At a terminal tuple the singleton
marginals suffice. For internal tuples we sample the full incoming and
outgoing lists and apply the deletion identities in both directions.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Law
variable {X I : Type} [Fintype I] [DecidableEq I]

theorem iid_perm (w : Law X) (p : Equiv.Perm I) (f : (I → X) → ℝ) :
    (w.iid I).avg (fun z => f (z ∘ p)) = (w.iid I).avg f := by
  let e : Equiv.Perm (I → w.Ω) := Equiv.arrowCongr p.symm (Equiv.refl w.Ω)
  exact Fintype.sum_equiv e _ _ fun z =>
    congrArg (· * f (fun i => w.draw (z (p i)))) (Equiv.prod_comp p (fun i => w.weight (z i))).symm

theorem iid_map {Z : Type} (w : Law X) (r : X → Z) (f : (I → Z) → ℝ) :
    (w.iid I).avg (fun z => f (r ∘ z)) = ((w.map r).iid I).avg f := rfl

end Law

namespace Sample
variable {X Z I A : Type} [Fintype I] [DecidableEq I]
    (w : Law X) (K : (I → X) → Law (I → Z))

def Permutes :=
  ∀ (p : Equiv.Perm I) (x : I → X) (f : (I → Z) → ℝ),
    (K x).avg (fun z => f (z ∘ p)) = (K (x ∘ p)).avg f

theorem labeled_exchangeable (hK : Permutes K) :
    Exchangeable ((w.iid I).bind K) id := by
  intro p f
  simp only [Law.bind_avg, id_eq]
  have h (x) : (K x).avg (fun z => f (fun j => z (p j))) = (K (x ∘ p)).avg f :=
    hK p x f
  simp only [h]
  exact w.iid_perm p (fun y => (K y).avg f)

theorem labeled_start (r : X → Z) (hK : ∀ x, (K x).Supports fun z => z = r ∘ x)
    (hn : ∀ x, (K x).Normal) (f : (I → Z) → ℝ) :
    ((w.iid I).bind K).avg f = ((w.map r).iid I).avg f := by
  rw [Law.bind_avg, ← Law.iid_map]
  apply Law.avg_congr
  intro i _
  exact ((K _).avg_congr (g := fun _ => f (r ∘ (w.iid I).draw i))
    (fun j hj => congrArg f (hK _ j hj))).trans ((K _).avg_const (hn _) _)

theorem labeled_terminal [Nonempty I] (single : X → Law Z)
    (hs : ∀ (x : I → X) (i : I) (f : Z → ℝ), (K x).avg (fun z => f (z i)) =
      (single (x i)).avg f) (hw : w.Normal) (f : Z → ℝ) :
    ((w.iid I).bind K).avg (fun z => (Law.uniform I).avg (fun i => f (z i))) =
      (w.bind single).avg f := by
  rw [Law.avg_comm]
  simp only [Law.bind_avg,hs]
  have he (i : I) : (w.iid I).avg (fun z => (single (z i)).avg f) =
      w.avg (fun x => (single x).avg f) := w.iid_marginal hw i (fun x => (single x).avg f)
  simp only [he, Law.avg_const _ (Law.uniform_normal I)]

section Joint
variable {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (J : B → Type) [∀ b, Fintype (J b)] [∀ b, DecidableEq (J b)]
    [∀ b, Nonempty (I ↪ J b)] (ρ : Law B) (v : B → Law X)
    (label : (I ↪ (Σ b, J b)) → ((Σ b, J b) → X) → (C → X) → Law A)

/-- A joint local draw. The output type A may retain the selectors as well
as all three labeled lists and any other locally queried data. -/
def joint : Law A :=
  (selections J I ρ).bind fun e => (children J v).bind fun z =>
    ((ρ.bind v).iid C).bind (label e z)

theorem joint_normal (hρ : ρ.Normal) (hv : ∀ b, (v b).Normal)
    (hn : ∀ e z y, (label e z y).Normal) : (joint J ρ v label).Normal :=
  Law.bind_normal (selections_normal J hρ) fun e =>
    Law.bind_normal (Law.independent_normal _ (fun j => hv j.1)) fun z =>
      Law.bind_normal (Law.iid_normal _ (Law.bind_normal hρ hv)) (hn e z)

/-- Deleting all outgoing slots recovers the prescribed parent law. -/
theorem joint_parent [Fintype X] (hv : ∀ b, (v b).Normal) (parent : A → I ⊕ C → Z)
    (K : (I ⊕ C → X) → Law (I ⊕ C → Z))
    (hdel : ∀ e z y f, (label e z y).avg (fun a => f (parent a)) =
      (K (Sum.elim (z ∘ e) y)).avg f) (f : (I ⊕ C → Z) → ℝ) :
    (joint J ρ v label).avg (fun a => f (parent a)) = (((ρ.bind v).iid (I ⊕ C)).bind K).avg f := by
  simp only [joint, Law.bind_avg, hdel]
  exact parent_product J ρ v hv (fun x => (K x).avg f)

omit [∀ b, Nonempty (I ↪ J b)] in
/-- Deleting incoming labels makes the selector independent of the
outgoing enlarged state, jointly with every other retained observation. -/
theorem joint_selection {Y : Type} (hρ : ρ.Normal) (hv : ∀ b, (v b).Normal)
    (out : A → Y) (sel : A → I ↪ (Σ b, J b)) (K : ((Σ b, J b) → X) → Law Y)
    (hdel : ∀ e z y (f : (I ↪ (Σ b, J b)) → Y → ℝ),
      (label e z y).avg (fun a => f (sel a) (out a)) = (K z).avg (f e))
    (f : (I ↪ (Σ b, J b)) → Y → ℝ) :
    (joint J ρ v label).avg (fun a => f (sel a) (out a)) =
      (selections J I ρ).avg (fun e => ((children J v).bind K).avg (f e)) := by
  have hn : ((ρ.bind v).iid C).Normal := Law.iid_normal _ (Law.bind_normal hρ hv)
  simp only [joint, Law.bind_avg, hdel, Law.avg_const _ hn]

end Joint
end Sample
end
end IntervalSums.Flow
