/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutWordFlow
public import IntervalSums.MachineTreeSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Binary ordered grammars as signed tree programs

Letters may be interleaved freely with the children. Dropping the letters
during optimization preserves exactly the list of production names in
preorder. The order and multiplicity of the child occurrences are kept.
-/
namespace IntervalSums.ServiceDP
open CutCommonWord Flow
variable {S T A : Type} {Γ : Grammar S T A}

def children : List (S ⊕ A) → List S
  | [] => []
  | .inl s :: ps => s :: children ps
  | .inr _ :: ps => children ps

theorem mem_children {ps : List (S ⊕ A)} {s : S} :
    s ∈ children ps ↔ .inl s ∈ ps := by
  induction ps with
  | nil => simp [children]
  | cons p ps ih => cases p <;> simp [children,ih]

def branch : List S → Branch S
  | [] => .leaf
  | [s] => .unary s
  | s :: t :: _ => .split s t

theorem mem_branch {s : S} {ss : List S} (h : (branch ss).Has s) : s ∈ ss := by
  match ss with
  | [] => cases h
  | [a] => simp [branch,Branch.Has] at h; simp [h]
  | a :: b :: xs => simp [branch,Branch.Has] at h; simp; grind

def machine (Γ : Grammar S T A) : System S T where
  src := Γ.src
  kids t := branch (children (Γ.parts t))
  root := Γ.root
  height := Γ.height
  down t s hs := Γ.down t s (mem_children.mp (mem_branch hs))

def Binary (Γ : Grammar S T A) := ∀ t, (children (Γ.parts t)).length ≤ 2

def preorder : Flow.Tree T → List T
  | .leaf t => [t]
  | .unary t x => t :: preorder x
  | .split t x y => t :: (preorder x ++ preorder y)

theorem pre_length (x : Flow.Tree T) : (preorder x).length = x.nodes := by
  induction x <;> simp [preorder,Tree.nodes, *]

theorem pre_score (x : Flow.Tree T) (φ : T → ℚ) :
    ((preorder x).map φ).sum = x.score φ := by
  induction x <;> simp [preorder,Tree.score, *]

theorem pre_emit (x : Flow.Tree T) (φ : T → Machine.Tape) :
    (preorder x).flatMap φ = Machine.TreeDP.emit φ x := by
  induction x <;> simp [preorder,Machine.TreeDP.emit, *]

inductive Forest (Γ : Grammar S T A) : List S → List T → Prop
  | nil : Forest Γ [] []
  | cons {s ss ts x} (h : (machine Γ).Valid s x) (t : Forest Γ ss ts) :
      Forest Γ (s :: ss) (preorder x ++ ts)

theorem assemble (hb : Binary Γ) (t : T) {ss ts} (eq : children (Γ.parts t) = ss)
    (h : Forest Γ ss ts) :
    ∃ x, (machine Γ).Valid (Γ.src t) x ∧ preorder x = t :: ts := by
  cases h with
  | nil => exact ⟨_,.leaf t (by simp [machine,eq,branch]),rfl⟩
  | @cons s ss ts x hx hs =>
    cases hs with
    | nil => exact ⟨_,.unary t (by simp [machine,eq,branch]) hx,by simp [preorder]⟩
    | @cons u us vs y hy hu =>
      cases hu with
      | nil => exact ⟨_,.split t (by simp [machine,eq,branch]) hx hy,by simp [preorder]⟩
      | cons => have := hb t; simp [eq] at this

theorem build (hb : Binary Γ) {ps ts ws} (h : Derives Γ ps ts ws) :
    Forest Γ (children ps) ts := by
  induction h with
  | nil => exact .nil
  | letter _ _ ih => exact ih
  | child t _ _ ih it =>
    obtain ⟨x,hx,e⟩ := assemble hb t rfl ih
    simpa only [e,List.cons_append] using! Forest.cons hx it


theorem to_tree (hb : Binary Γ) {ts ws} (h : Accepted Γ ts ws) :
    ∃ x, (machine Γ).Accepted x ∧ preorder x = ts := by
  obtain ⟨s,hs,hd⟩ := h
  have hh : Forest Γ [s] ts := build hb hd
  cases hh with
  | @cons _ _ _ x hx tail =>
    cases tail
    exact ⟨x,by rw [System.Accepted,hx.top]; exact ⟨hs,hx⟩,by simp⟩

inductive Children (Γ : Grammar S T A) : List S → List T → Prop
  | nil : Children Γ [] []
  | cons {s ss ts us w} (h : Derives Γ [.inl s] ts w) (t : Children Γ ss us) :
      Children Γ (s :: ss) (ts ++ us)

theorem restore {ps : List (S ⊕ A)} {ts} (h : Children Γ (children ps) ts) :
    ∃ w, Derives Γ ps ts w := by
  induction ps generalizing ts with
  | nil =>
    change Children Γ [] ts at h
    cases h
    exact ⟨_,.nil⟩
  | cons p ps ih =>
    cases p with
    | inr a =>
      obtain ⟨_,g⟩ := ih h
      exact ⟨_,.letter a g⟩
    | inl s =>
      change Children Γ (s :: children ps) ts at h
      cases h with
      | cons hd tail =>
        obtain ⟨_,g⟩ := ih tail
        exact ⟨_,hd.append g⟩

def sequence : Branch S → List S
  | .leaf => []
  | .unary s => [s]
  | .split s u => [s,u]

theorem shape (hb : Binary Γ) {t : T} {b : Branch S} (e : (machine Γ).kids t = b) :
    children (Γ.parts t) = sequence b := by
  subst b
  have hh := hb t
  change _ = sequence (branch (children (Γ.parts t)))
  generalize children (Γ.parts t) = ss at *
  match ss with
  | [] | [_] | [_,_] => rfl
  | _ :: _ :: _ :: _ => simp at hh

theorem single (t : T) {ts} (h : Children Γ (children (Γ.parts t)) ts) :
    ∃ w, Derives Γ [.inl (Γ.src t)] (t :: ts) w := by
  obtain ⟨_,g⟩ := restore h
  have u := Derives.child t g .nil
  simp only [List.append_nil] at u
  exact ⟨_,u⟩

theorem to_word (hb : Binary Γ) {x : Flow.Tree T} {s : S}
    (h : (machine Γ).Valid s x) : ∃ w, Derives Γ [.inl s] (preorder x) w := by
  induction h with
  | leaf t e => exact single t (by rw [shape hb e]; exact .nil)
  | unary t e _ ih =>
    obtain ⟨_,h⟩ := ih
    apply single t
    rw [shape hb e]
    simpa using! Children.cons h .nil
  | split t e _ _ il ir =>
    obtain ⟨_,l⟩ := il
    obtain ⟨_,r⟩ := ir
    apply single t
    rw [shape hb e]
    simpa using! Children.cons l (.cons r .nil)

theorem from_tree (hb : Binary Γ) {x : Flow.Tree T} (h : (machine Γ).Accepted x) :
    ∃ w, Accepted Γ (preorder x) w := by
  obtain ⟨w,hd⟩ := to_word hb h.2
  exact ⟨w,_,h.1,hd⟩

end IntervalSums.ServiceDP
