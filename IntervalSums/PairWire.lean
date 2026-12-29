/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairRealization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common edge format for the paired lists

A state carries a verification record and, below the target, an ordered
list of labelled addresses. At the target no incoming list is exposed.
Reading the list at the lower endpoint puts the copied and fresh slots
in the fixed order of the edge. Their distinction is private to the tuple.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Flow.System Layout Draw Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

abbrev Wire (F X : Type) (m q l : ℕ) :=
  F × Option (Σ k : Fin (m+1), Fin (slots q k.val l) → PairMarked X q l)

namespace Wire
variable {F X I C : Type} {m q t l : ℕ}

def send (z : F) (ht : t ≤ m) (y : Fin (slots q t l) → PairMarked X q l) :
    Wire F X m q l := (z,some ⟨⟨t,Nat.lt_succ_of_le ht⟩,y⟩)

def side (j : Bool) : Port := if j then .right else .left

def store (z : Port → F) (ht : t+1 ≤ m) (u : (I ⊕ C) ≃ Fin (slots q t l)) :
    Store (Wire F X m q l) X I C q t l where
  input y := if t = 0 then (z .source,none)
    else send (z .source) (Nat.le_of_succ_le ht) (y ∘ u.symm)
  output j := send (z (side j)) ht

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (z : Port → F) (ht : t+1 ≤ m) (u : (I ⊕ C) ≃ Fin (slots q t l))
    (μ : Law Bool) (v : Bool → Law X) (code : X → PairMarked X q l)

def listLaw (a : F) (h : t ≤ m) (w : Law X) (c : X → PairMarked X q l) :=
  ((w.map c).iid (Fin (slots q t l))).map (send a h)

theorem outgoing (j : Bool) :
    ((store z ht u).report μ v code (side j)) =
      listLaw (z (side j)) ht (v j) code := by
  cases j <;> rfl

theorem start (h : t = 0) (hμ : μ.Normal) (hv : ∀ j, (v j).Normal)
    (f : Wire F X m q l → ℝ) :
    ((store z ht u).report μ v code .source).avg f = f (z .source,none) := by
  have hn : (((μ.bind v).map code).iid (I ⊕ C)).Normal :=
    Law.iid_normal _ (show ((μ.bind v).map code).Normal from Law.bind_normal hμ hv)
  simp only [Store.report,store,Law.map_avg,if_pos h,Law.avg_const _ hn]

theorem reorder {A B Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Y] (w : Law Y) (hw : w.Normal) (e : A ≃ B) (f : (B → Y) → ℝ) :
    (w.iid A).avg (fun z => f (z ∘ e.symm)) = (w.iid B).avg f := by
  refine Law.eq_independent ((w.iid A).map (fun z => z ∘ e.symm)) (fun _ => w) ?_ f
  intro k
  exact Law.independent_select (fun _ : A => w) (fun _ => hw) e.symm.toEmbedding k

theorem incoming [Fintype X] (h : t ≠ 0) (hμ : μ.Normal) (hv : ∀ j, (v j).Normal)
    (f : Wire F X m q l → ℝ) :
    ((store z ht u).report μ v code .source).avg f =
      (listLaw (z .source) (Nat.le_of_succ_le ht) (μ.bind v) code).avg f := by
  simp only [Store.report,store,Law.map_avg,if_neg h,listLaw]
  exact reorder ((μ.bind v).map code) (Law.bind_normal hμ hv) u
    (fun y => f (send (z .source) (Nat.le_of_succ_le ht) y))

end Wire
end
end IntervalSums.Upper.NamedKey.GridFit
