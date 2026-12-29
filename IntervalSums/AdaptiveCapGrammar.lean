/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite expansion for capacity constraints

One rule copy has a single source store. Its children are computed by
the command, with no guesses for the states of later children.
-/
namespace IntervalSums.Adaptive.Cap.Layout
open CutCommonWord
variable {S R A : Type} {n : ℕ} {G : Grammar S R A} (L : Layout G n) (P : Config n)

/-- The upper test and the range check on the output store. The latter is
automatic on reachable copies that pass the former. -/
def Allowed (x : R × Store P) : Prop :=
  let v := (L.op x.1).step P (L.slot (G.src x.1)) x.2.val
  v.b ≤ P.u (L.op x.1).pivot ∧ Good P v

abbrev Rule := {x : R × Store P // L.Allowed P x}

def erase (t : L.Rule P) : R := t.val.1

def next (t : L.Rule P) (s : S) : Store P :=
  ⟨_,Cmd.good_pass t.property.2 (L.op (L.erase P t)) (L.slot s)⟩

def decorate {D : Type} (f : S → D) : S ⊕ A → (S × D) ⊕ A
  | .inl s => .inl (s,f s)
  | .inr a => .inr a

def forget {D : Type} : (S × D) ⊕ A → S ⊕ A
  | .inl s => .inl s.1
  | .inr a => .inr a

theorem mem_decorate {D : Type} {f : S → D} {s : S × D} {ps : List (S ⊕ A)}
    (h : .inl s ∈ ps.map (decorate f)) :
    .inl s.1 ∈ ps ∧ s.2 = f s.1 := by
  obtain ⟨x,hx,e⟩ := List.mem_map.mp h
  cases x with
  | inl v =>
    cases e
    exact ⟨hx,rfl⟩
  | inr _ => cases e

theorem forget_decorate {D : Type} (f : S → D) (ps : List (S ⊕ A)) :
    (ps.map (decorate f)).map forget = ps := by
  rw [List.map_map]
  have h : (forget ∘ decorate (A := A) f) = id := by funext x; cases x <;> rfl
  rw [h,List.map_id]

theorem owned_decorate {D : Type} (f : S → D) (ps : List (S ⊕ A)) (z : ℕ) :
    owned (fun s => L.slot s.1) (ps.map (decorate f)) z = owned L.slot ps z := by
  induction ps with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [decorate,owned,ih]

def expand : Grammar (S × Store P) (L.Rule P) A where
  src t := (G.src (L.erase P t),t.val.2)
  parts t := (G.parts (L.erase P t)).map (decorate (L.next P t))
  root s := G.root s.1 ∧ s.2 = empty P
  height s := G.height s.1
  down _ _ h := G.down _ _ (mem_decorate h).1

theorem project {ps ts ws} (h : Derives (L.expand P) ps ts ws) :
    Derives G (ps.map forget) (ts.map (L.erase P)) ws := by
  induction h with
  | nil => exact .nil
  | letter a _ ih => exact .letter a ih
  | child t _ _ ih ih' =>
    simp only [expand,forget_decorate] at ih
    simp only [List.map_cons,List.map_append]
    exact .child (L.erase P t) ih ih'

def At (f : ℕ → ℕ) (s : S) (x : Store P) :=
  Ready P (L.slot s) (L.phase s) x.val f

theorem root_at {s : S} (h : G.root s) : L.At P (fun _ => 0) s (empty P) := by
  rw [At,(L.root s h).2]
  exact ready_empty ..

theorem pivot_in (t : R) : (Cell.mk 1 n).Has (L.op t).pivot :=
  (L.form t).mem.of_sub (L.sub _)

theorem allowed_of_test {f : ℕ → ℕ} {t : R} {x : Store P}
    (a : L.At P f (G.src t) x)
    (b : ((L.op t).step P (L.slot (G.src t)) x.val).b ≤ P.u (L.op t).pivot) :
    L.Allowed P (t,x) :=
  ⟨b,Cmd.good_step (L.form t) x.property a
    (b.trans (P.bound _ (L.pivot_in t).1 (L.pivot_in t).2))⟩

theorem child_at {f : ℕ → ℕ} {t : L.Rule P} {s : S}
    (a : L.At P f (G.src (L.erase P t)) t.val.2)
    (h : .inl s ∈ G.parts (L.erase P t)) :
    L.At P (fun z => f z + (L.op (L.erase P t)).weight z) s (L.next P t s) :=
  Cmd.advance (L.form _) t.val.2.property a ((L.sub _).trans P.sub) (L.child _ _ h)

@[simp] theorem load_cons (t : R) (ts : List R) (z : ℕ) :
    L.load (t :: ts) z = (L.op t).weight z + L.load ts z := by simp [load]

@[simp] theorem load_append (ts us : List R) (z : ℕ) :
    L.load (ts ++ us) z = L.load ts z + L.load us z := by simp [load]

end IntervalSums.Adaptive.Cap.Layout
