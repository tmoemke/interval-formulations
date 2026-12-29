/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPInput
public import IntervalSums.AdaptiveCapListing
public import IntervalSums.MachineDistinctRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Reading the child occurrences of a sparse grammar column -/
namespace IntervalSums.ServiceDP
open CutCommonWord Adaptive.Cap Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {S A : ι → Type}
    {key : (i : ι) → S i → Tape} {name : (i : ι) → A i → Tape}

def child {S A : Type} (e : S → Tape) : S ⊕ A → Tape
  | .inl s => Frame.encode (e s) []
  | .inr _ => []

theorem child_table {S A : Type} (key : S → Tape) (ps : List (S ⊕ A)) :
    ps.flatMap (child key) = table key (children ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> simp only [children,List.flatMap_cons,child,ih,table_cons,
      frame_append,List.nil_append]

theorem children_pt {ps : (i : ι) → List (S i ⊕ A i)}
    (h : PT R x (fun i => table (Listing.part (key i) (name i)) (ps i))) :
    PT R x (fun i => table (key i) (children (ps i))) := by
  apply (h.collect (fun i => child (key i)) ?_).eq (fun _ => child_table _ _)
  let bit := fun i => Sum.elim (fun _ : S i => false) (fun _ : A i => true)
  let code := fun i => Sum.elim (key i) (name i)
  have z := h.localInput.left.eq (z := fun j => Frame.encode
    [bit j.1 (record ps j)] (code j.1 (record ps j))) (by
      intro j;dsimp only; cases record ps j <;> rfl)
  have b := PT.const z.input []
  apply (z.left.ite b (z.right.pair b)).eq
  intro j
  cases record ps j <;> rfl

def deps {S : Type} (key : S → Tape) (s : S) (ss : List S) : Tape :=
  let b := branch ss
  Frame.encode [TreeDP.binary b] (Frame.encode [TreeDP.nonempty b]
    (Frame.encode (key (TreeDP.left s b)) (key (TreeDP.right s b))))

theorem deps_pt {s : (i : ι) → S i} {l : (i : ι) → List (S i)}
    (h : PT R x (fun i => table (key i) (l i))) (hs : PT R x (fun i => key i (s i))) :
    PT R x (fun i => deps (key i) (s i) (l i)) := by
  have n := h.size.countNat
  have one := n.ltNat (PT.const h.input (field 1))
  have two := n.ltNat (PT.const h.input (field 2))
  have tt := PT.const h.input [true]
  have ff := PT.const h.input [false]
  apply one.split
  · let J := {i // decide ((l i).length < 1) = false}
    have pos (j : J) : 0 < (l j.val).length := Nat.le_of_not_gt (of_decide_eq_false j.property)
    have rows := (h.pull (fun j : J => j.val)).eq (z := fun j =>
        Frame.encode (key j.val ((l j.val)[0]'(pos j))) (table (key j.val) ((l j.val).drop 1)))
        (by intro j;exact congrArg (table _) (List.drop_eq_getElem_cons (pos j)))
    apply (two.pull (fun j : J => j.val)).split
    · let K := {j : J // decide ((l j.val).length < 2) = false}
      let ix := fun u : K => u.val.val
      have pos' (u : K) : 1 < (l (ix u)).length := by
        have := of_decide_eq_false u.property
        exact Nat.le_of_not_gt this
      have tail := (rows.right.pull (fun u : K => u.val)).eq (z := fun u =>
        Frame.encode (key (ix u) ((l (ix u))[1]'(pos' u))) (table (key (ix u)) ((l (ix u)).drop 2)))
        (by intro u;exact congrArg (table _) (List.drop_eq_getElem_cons (pos' u)))
      have a := tt.pull ix
      apply (a.pair (a.pair ((rows.left.pull (fun u : K => u.val)).pair tail.left))).eq
      intro u
      suffices hh : ∀ (ss : List (S (ix u))) (hp : 1 < ss.length),
          Frame.encode [true] (Frame.encode [true] (Frame.encode
            (key (ix u) ss[0]) (key (ix u) ss[1]))) = deps (key (ix u)) (s (ix u)) ss from
        hh _ (pos' u)
      rintro (_|⟨a,_|⟨b,ss⟩⟩) hp <;> first | rfl | simp at hp
    · let K := {j : J // decide ((l j.val).length < 2) = true}
      let ix := fun u : K => u.val.val
      apply ((ff.pull ix).pair ((tt.pull ix).pair
        ((hs.pull ix).pair (rows.left.pull (fun u : K => u.val))))).eq
      intro u
      have e : (l (ix u)).length = 1 :=
        Nat.le_antisymm (Nat.le_of_lt_succ (of_decide_eq_true u.property)) (pos u.val)
      suffices hh : ∀ (ss : List (S (ix u))) (hp : 0 < ss.length), ss.length = 1 →
          Frame.encode [false] (Frame.encode [true] (Frame.encode
            (key (ix u) (s (ix u))) (key (ix u) ss[0]))) = deps (key (ix u)) (s (ix u)) ss from
        hh _ (pos u.val) e
      rintro (_|⟨a,_|⟨b,ss⟩⟩) hp he <;> first | rfl | simp at he
  · apply ((ff.pair (ff.pair (hs.pair hs))).pull Subtype.val).eq
    intro j
    have he : l j.val = [] := by simpa using j.property
    rw [he];rfl

end IntervalSums.ServiceDP
