/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCode
public import IntervalSums.MachineMapPT
public import IntervalSums.MachineRatPTDyadic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A stack scan of the sparse preorder code
A frame is consumed for every tree record, including an empty subtree.
The context at a child can depend on both counts at its parent.
-/
namespace IntervalSums.Adaptive
open Machine

abbrev Mark := Option (ℕ × ℕ)

def raw : Mark → Tape
  | none => []
  | some (p,s) => field p ++ field s

structure Scan (A : Type) where
  enc : A → Tape
  next : A → ℕ → ℕ → A × A
  size : A → ℕ
  cost : ∀ a, (enc a).length ≤ size a
  down : ∀ a p s, size (next a p s).1 ≤ size a ∧ size (next a p s).2 ≤ size a

namespace Scan
variable {A : Type} (P : Scan A)

def kids : A × Mark → List A
  | (_,none) => []
  | (a,some (p,s)) => [(P.next a p s).1,(P.next a p s).2]

def visit : Tree → A → List (A × Mark)
  | .nil, a => [(a,none)]
  | .node p s l r, a => (a,some (p,s)) ::
    (visit l (P.next a p s).1 ++ visit r (P.next a p s).2)

def label (v : A × Mark) := Frame.encode (P.enc v.1) (raw v.2)

theorem input (t : Tree) (a : A) :
    table (fun v => raw v.2) (P.visit t a) = t.code := by
  induction t generalizing a with
  | nil => rfl
  | node p s l r hl hr => rw [visit,table_cons,table_append,hl,hr,Tree.code_node]; rfl

def pop (st : List A) (v : A × Mark) := P.kids v ++ st.tail
def pending (l : List (A × Mark)) (a : A) (k : ℕ) :=
  (l.take k).foldl P.pop [a]

theorem finish (t : Tree) (a : A) (s : List A) :
    (P.visit t a).foldl P.pop (a :: s) = s := by
  induction t generalizing a s with
  | nil => rfl
  | node p q l r hl hr =>
    rw [visit,List.foldl_cons,List.foldl_append]
    exact (congrArg (fun st => (P.visit r (P.next a p q).2).foldl P.pop st)
      (hl (P.next a p q).1 ((P.next a p q).2 :: s))).trans (hr _ _)

theorem top (t : Tree) (a : A) (s : List A) (k : ℕ) (h : k < (P.visit t a).length) :
    ∃ tail, ((P.visit t a).take k).foldl P.pop (a :: s) =
      (P.visit t a)[k].1 :: tail := by
  induction t generalizing a s k with
  | nil =>
    have : k = 0 := by simp [visit] at h; omega
    subst k; exact ⟨s,rfl⟩
  | node p q l r hl hr =>
    cases k with
    | zero => exact ⟨s,rfl⟩
    | succ k =>
      simp only [visit,List.take_succ_cons,List.foldl_cons,List.getElem_cons_succ] at *
      by_cases e : k < (P.visit l (P.next a p q).1).length
      · rw [List.take_append_of_le_length e.le,List.getElem_append_left e]
        exact hl _ ((P.next a p q).2 :: s) k e
      · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_gt e),List.foldl_append,
          List.getElem_append_right (Nat.le_of_not_gt e)]
        simp only [pop,kids,List.tail_cons,List.cons_append,List.nil_append]
        rw [P.finish]
        apply hr

theorem bounded (t : Tree) (a : A) (v : A × Mark) (hv : v ∈ P.visit t a) :
    P.size v.1 ≤ P.size a := by
  induction t generalizing a with
  | nil => simp [visit] at hv; subst v; exact le_rfl
  | node p q l r hl hr =>
    simp only [visit,List.mem_cons,List.mem_append] at hv
    rcases hv with rfl|e|e
    · exact le_rfl
    · exact (hl _ e).trans (P.down a p q).1
    · exact (hr _ e).trans (P.down a p q).2

theorem stack (l : List (A × Mark)) (a : A)
    (h : ∀ v ∈ l, P.size v.1 ≤ P.size a) :
    (table P.enc (l.foldl P.pop [a])).length ≤ (1+2*l.length)*(2*P.size a+1) := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.foldl_nil,table_cons,table_nil,Frame.length_encode,List.length_nil]
           have := P.cost a; omega
  | append_singleton l v ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,pop,table_append,List.length_append]
    specialize ih (fun w hw => h _ (by simp [hw]))
    have tail : (table P.enc (l.foldl P.pop [a]).tail).length ≤
        (table P.enc (l.foldl P.pop [a])).length := by
      cases l.foldl P.pop [a] <;> simp [Frame.length_encode]
    have cost : (table P.enc (P.kids v)).length ≤ 2*(2*P.size a+1) := by
      have hv := h v (by simp)
      rcases v with ⟨b,_|⟨p,q⟩⟩
      · exact Nat.zero_le _
      · have d := P.down b p q
        have := P.cost (P.next b p q).1
        have := P.cost (P.next b p q).2
        simp only [kids,table_cons,table_nil,Frame.length_encode,List.length_nil] at *
        omega
    rw [List.length_append,List.length_singleton,show 1+2*(l.length+1) = (1+2*l.length)+2 by omega, Nat.add_mul]
    omega
end Scan
end IntervalSums.Adaptive
