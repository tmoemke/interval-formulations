/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairWire
public import IntervalSums.PairLengths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One finite format for all paired lists

An enabled port records the list parameters and the marked addresses
in slot order. A disabled port displays only the empty tag. Its law
therefore does not depend on the parameters or the address sampler.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Flow.System Layout Draw
noncomputable section

set_option synthInstance.maxSize 4096

abbrev Envelope (m : ℕ) (X : Type) :=
  Option (Σ d : Fin (m+1), Σ l : Fin (m+1), Σ t : Fin (m+2),
    Fin (slots (2^d.val) t.val l.val) → PairMarked X (2^d.val) l.val)

namespace Envelope
variable {m d l t : ℕ} {X I C : Type}

section
variable (hd : d ≤ m) (hl : l ≤ m) (ht : t ≤ m+1)

def send (z : Fin (slots (2^d) t l) → PairMarked X (2^d) l) : Envelope m X :=
  some ⟨⟨d,Nat.lt_succ_of_le hd⟩,⟨l,Nat.lt_succ_of_le hl⟩,⟨t,Nat.lt_succ_of_le ht⟩,z⟩

def emit (gate : Bool) (z : Fin (slots (2^d) t l) → PairMarked X (2^d) l) : Envelope m X :=
  if gate then send hd hl ht z else none

def law (gate : Bool) (w : Law X) (code : X → PairMarked X (2^d) l) : Law (Envelope m X) :=
  if gate then ((w.map code).iid (Fin (slots (2^d) t l))).map (send hd hl ht)
  else Law.pure none

theorem normal (gate : Bool) (w : Law X) (code : X → PairMarked X (2^d) l)
    (hw : w.Normal) : (law hd hl ht gate w code).Normal := by
  cases gate
  · simp [law,Law.Normal]
  · exact Law.iid_normal _ (show (w.map code).Normal from hw)

theorem disabled (w : Law X) (code : X → PairMarked X (2^d) l) :
    law hd hl ht false w code = Law.pure none := rfl

theorem emit_avg (gate : Bool) (w : Law X) (code : X → PairMarked X (2^d) l)
    (hw : w.Normal) (f : Envelope m X → ℝ) :
    ((w.map code).iid (Fin (slots (2^d) t l))).avg (fun z => f (emit hd hl ht gate z)) =
      (law hd hl ht gate w code).avg f := by
  cases gate
  · rw [disabled,Law.pure_avg]
    have hn : ((w.map code).iid (Fin (slots (2^d) t l))).Normal :=
      Law.iid_normal _ (show (w.map code).Normal from hw)
    simp only [emit,Bool.false_eq_true,if_false]
    exact Law.avg_const _ hn (f none)
  · rfl

end

section
variable (hd : d ≤ m) (hl : l ≤ m) (ht : t ≤ m) (gate : Port → Bool)
    (u : (I ⊕ C) ≃ Fin (slots (2^d) t l))

def store : Store (Envelope m X) X I C (2^d) t l where
  input z := emit hd hl (ht.trans (Nat.le_succ m)) (gate .source) (z ∘ u.symm)
  output j := emit hd hl (Nat.succ_le_succ ht) (gate (Wire.side j))

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (μ : Law Bool) (v : Bool → Law X) (code : X → PairMarked X (2^d) l)

theorem incoming [Fintype X] (hμ : μ.Normal) (hv : ∀ j, (v j).Normal) (f : Envelope m X → ℝ) :
    ((store hd hl ht gate u).report μ v code .source).avg f =
      (law hd hl (ht.trans (Nat.le_succ m)) (gate .source) (μ.bind v) code).avg f := by
  refine Eq.trans ?_ (emit_avg _ _ _ _ _ _ (Law.bind_normal hμ hv) f)
  exact Wire.reorder ((μ.bind v).map code) (Law.bind_normal hμ hv) u
    (fun z => f (emit hd hl (ht.trans (Nat.le_succ m)) (gate .source) z))

theorem outgoing (j : Bool) (hv : ∀ j, (v j).Normal) (f : Envelope m X → ℝ) :
    ((store hd hl ht gate u).report μ v code (Wire.side j)).avg f =
      (law hd hl (Nat.succ_le_succ ht) (gate (Wire.side j)) (v j) code).avg f := by
  cases j <;> exact emit_avg _ _ _ _ _ _ (hv _) f

end

section
variable [Fintype X] {d' l' t' : ℕ} {hd : d ≤ m} {hl : l ≤ m} {ht : t ≤ m+1}
    {hd' : d' ≤ m} {hl' : l' ≤ m} {ht' : t' ≤ m+1}
    {gate gate' : Bool} {w w' : Law X}
    {code : X → PairMarked X (2^d) l} {code' : X → PairMarked X (2^d') l'}

/-- The address measures need only agree on averages. In particular a
split sampler and a direct sampler may use different finite spaces.
Only labels at addresses of positive mass need to agree. -/
theorem congr_support (hg : gate = gate')
    (hon : gate = true → d = d' ∧ l = l' ∧ t = t' ∧
      (∀ g, w.avg g = w'.avg g) ∧ w.Supports (fun x => HEq (code x) (code' x)))
    (f : Envelope m X → ℝ) :
    (law hd hl ht gate w code).avg f = (law hd' hl' ht' gate' w' code').avg f := by
  subst gate'
  cases gate
  · rfl
  obtain ⟨rfl,rfl,rfl,hw,hc⟩ := hon rfl
  simp only [law,if_true,Law.map_avg]
  apply Law.eq_independent _ (fun _ => w'.map code')
  intro g
  refine (Law.independent_prod (fun _ : Fin (slots (2^d) t l) => w.map code) g).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Law.map_avg,Law.map_avg,← hw]
  exact w.avg_congr fun j hj => congrArg (g i) (eq_of_heq (hc j hj))

theorem congr_of_on (hg : gate = gate')
    (hon : gate = true → d = d' ∧ l = l' ∧ t = t' ∧
      (∀ g, w.avg g = w'.avg g) ∧ HEq code code') (f : Envelope m X → ℝ) :
    (law hd hl ht gate w code).avg f = (law hd' hl' ht' gate' w' code').avg f := by
  refine congr_support hg (fun h => ?_) f
  obtain ⟨rfl,rfl,rfl,hw,hc⟩ := hon h
  exact ⟨rfl,rfl,rfl,hw,fun j _ => heq_of_eq (congrFun (eq_of_heq hc) _)⟩

theorem congr (ed : d = d') (el : l = l') (et : t = t') (hg : gate = gate')
    (hw : ∀ g, w.avg g = w'.avg g) (hc : gate = true → HEq code code') (f : Envelope m X → ℝ) :
    (law hd hl ht gate w code).avg f = (law hd' hl' ht' gate' w' code').avg f :=
  congr_of_on hg (fun h => ⟨ed,el,et,hw,hc h⟩) f

end
end Envelope
end
end IntervalSums.Upper.NamedKey.GridFit
