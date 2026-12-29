/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTrimPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Retrieving either immediate subtree in polynomial tape time -/
namespace IntervalSums.Adaptive
open Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem select_pt {A : Type} {p : ι → Prop} [∀ i, Decidable (p i)]
    (e : A → Tape) {a b : ι → A}
    (h : PT R x (fun i => [decide (p i)])) (u : PT R x (fun i => e (a i)))
    (v : PT R x (fun i => e (b i))) :
    PT R x (fun i => e (if p i then a i else b i)) := by
  apply (h.ite u v).eq; intro i; by_cases q : p i <;> simp [q]

namespace Parts
abbrev Flags := Bool × Bool
def code (a : Flags) := Frame.encode [a.1] [a.2]
def next (a : Flags) (b : Bool) : Flags := (false,if a.1 then b else a.2)
def scan (d : Bool) : Scan Flags where
  enc := code
  next a _ _ := (next a d,next a (!d))
  size _ := 4
  cost _ := le_rfl
  down _ _ _ := ⟨le_rfl,le_rfl⟩

theorem fast (d : Bool) : (scan d).Fast := by
  intro I r w b p q h _ _
  change PT _ _ (fun i => code (b i)) at h
  have g (u : Bool) : PT r w (fun i => code (next (b i) u)) := by
    apply ((PT.const h.input [false]).pair (h.left.ite (PT.const h.input [u]) h.right)).eq
    intro i; cases e : (b i).1 <;> simp [next,code,e]
  exact (g d).pair ((g (!d)).pair (PT.const h.input []))

def emit (v : Flags × Mark) : Tape := if v.1.2 then Frame.encode (raw v.2) [] else []

theorem keep (t : Tree) (d f : Bool) :
    ((scan d).visit t (false,f)).flatMap emit = if f then t.code else [] := by
  induction t with
  | nil => simp [Scan.visit,emit,raw]
  | node p q l r hl hr =>
    rw [Scan.visit,List.flatMap_cons,List.flatMap_append]
    change emit ((false,f),some (p,q)) ++
      (((scan d).visit l (false,f)).flatMap emit ++
       ((scan d).visit r (false,f)).flatMap emit) = _
    rw [hl,hr]; cases f <;> simp [emit,raw,frame_append]

def select (d : Bool) (t : Tree) := if d then t.lower else t.upper

theorem extract (t : Tree) (d : Bool) :
    ((scan d).visit t (true,false)).flatMap emit =
      match t with | .nil => [] | .node _ _ _ _ => (select d t).code := by
  cases t with
  | nil => rfl
  | node p q l r =>
    rw [Scan.visit,List.flatMap_cons,List.flatMap_append]
    change [] ++ (((scan d).visit l (false,d)).flatMap emit ++
       ((scan d).visit r (false,!d)).flatMap emit) = _
    rw [keep,keep]; cases d <;> simp [select,Tree.lower,Tree.upper]
end Parts

namespace Tree
def mark : Tree → Mark
  | nil => none
  | node p q _ _ => some (p,q)
def rest : Tree → Tape
  | nil => []
  | node _ _ l r => l.code ++ r.code

theorem frame (t : Tree) : t.code = Frame.encode (raw t.mark) t.rest := by
  cases t with
  | nil => rfl
  | node => rw [code_node]; rfl

variable {t : ι → Tree}
theorem mark_pt (h : PT R x (fun i => (t i).code)) :
    PT R x (fun i => raw (t i).mark) := (h.eq (fun i => frame (t i))).left

theorem root_pt (d : Bool) (h : PT R x (fun i => (t i).code)) :
    PT R x (fun i => field ((t i).atRoot d)) :=
  (cnt_pt d (mark_pt h)).eq (fun i => by cases t i <;> rfl)

theorem part_pt (d : Bool) (ht : PT R x (fun i => (t i).code)) :
    PT R x (fun i => (Parts.select d (t i)).code) := by
  have g := Scan.emit (a := fun _ => (true,false)) (Parts.fast d) ht
    (PT.const ht.input (Parts.code (true,false))) (Bound.const R 4) (fun _ => Parts.emit)
    (by
      intro I ix y b _ hc hm
      change PT _ _ (fun j => Parts.code (b j).1) at hc
      exact hc.right.ite (hm.pair (PT.const hm.input [])) (PT.const hm.input []))
  apply ((present_pt (mark_pt ht)).ite g (PT.const ht.input nil.code)).eq
  intro i
  rw [Parts.extract]
  cases t i <;> cases d <;> rfl

theorem lower_pt (ht : PT R x (fun i => (t i).code)) :
    PT R x (fun i => (t i).lower.code) := part_pt true ht

theorem upper_pt (ht : PT R x (fun i => (t i).code)) :
    PT R x (fun i => (t i).upper.code) := part_pt false ht

def headCode (p q : ℕ) := Frame.encode (field p ++ field q) []

def filled (t : Tree) (d : Bool) (k : ℕ) : Tape :=
  headCode (t.atRoot true + if d then k else 0)
    (t.atRoot false + if d then 0 else k)

theorem grow_code (t l r : Tree) (d : Bool) (k : ℕ) :
    (t.grow d k l r).code = t.filled d k ++ l.code ++ r.code := by
  simp [grow,filled,headCode,frame_append]

theorem filled_pt {k : ι → ℕ} (d : Bool) (ht : PT R x (fun i => (t i).code))
    (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => (t i).filled d (k i)) := by
  have a := root_pt true ht
  have b := root_pt false ht
  have z := PT.const ht.input (field 0)
  cases d
  · exact ((a.addNat z).append (b.addNat hk)).pair (PT.const ht.input [])
  · exact ((a.addNat hk).append (b.addNat z)).pair (PT.const ht.input [])
end Tree
end IntervalSums.Adaptive
