/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Decorated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a decorated derivation

At a physical leaf only the first visit carries a label. The remaining
zero transitions have total price zero and collapse to the same leaf.
-/

namespace IntervalSums.Decorated
noncomputable section
variable {n H D : ℕ} {A S I Z B : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

namespace Rules
variable {s : Ordinary.State n H D S} {L R T : Marks.Tree} {e l u j : ℕ}
    {b p q : Option B} {a : ℝ}

theorem Annotated.present (h : W.Annotated T e l u b a) (hlt : l < u) :
    ∃ c, b = some c := by
  cases h with
  | gap => exact (lt_irrefl _ hlt).elim
  | leaf | node => exact ⟨_,rfl⟩

theorem Annotated.gap_info (h : W.Annotated .gap e l u b a) :
    b = none ∧ a = 0 ∧ l = u := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

/-- Semantics of a decorated incoming state, allowing an unpriced
continuation only on level zero. -/
def Shows (W : Rules B) (s : Ordinary.State n H D S) (T : Marks.Tree) :
    Option B → ℝ → Prop
  | none, a => s.level.val = 0 ∧ a = 0
  | some b, a => W.Annotated T s.level.val s.lo.val (s.hi.val+1) (some b) a

theorem shows_leaf (h : s.level.val = 0) (hle : s.lo.val ≤ s.hi.val) :
    W.Shows s .leaf b a ↔ W.entry s b ∧ W.charge s b = a := by
  cases b with
  | none => simp [Shows,entry,charge,h,eq_comm]
  | some c =>
    rw [Shows,entry,charge,h]
    constructor
    · intro ha
      cases ha with
      | leaf _ ok => exact ⟨ok,rfl⟩
    · rintro ⟨ok,rfl⟩
      exact .leaf (Nat.lt_succ_of_le hle) ok

theorem shows_node (h : s.level.val = e+1) (hle : s.lo.val ≤ s.hi.val) :
    W.Shows s (.node j L R) b a ↔
      ∃ c p q x y, b = some c ∧ W.node s.level.val s.lo.val j (s.hi.val+1) c p q ∧
        W.Annotated L e s.lo.val j p x ∧ W.Annotated R e j (s.hi.val+1) q y ∧
        W.charge s b + (x+y) = a := by
  constructor
  · intro ha
    cases b with
    | none => simp [Shows,h] at ha
    | some c =>
      rw [Shows,h] at ha
      cases ha with
      | node _ ok hl hr =>
        refine ⟨c,_,_,_,_,rfl,?_,hl,hr,?_⟩
        · rwa [h]
        · rw [charge,h]
  · rintro ⟨c,p,q,x,y,rfl,ok,hl,hr,rfl⟩
    rw [Shows,charge,h]
    rw [h] at ok
    exact .node (Nat.lt_succ_of_le hle) ok hl hr

end Rules

theorem read {s : State n H D S B} {z : Flow.Tree (Tuple P X δ H D W)}
    (h : (grammar P X δ H D W).Valid s z) :
    W.Shows s.1 (Ordinary.erase (forget z)) s.2 (z.total price) := by
  have bounded := (Ordinary.node_rectangle (forget_valid h)).1
  induction h with
  | leaf t he =>
    obtain ⟨⟨⟨⟨s,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q k = .leaf at he
    change s.lo.val ≤ s.hi.val at bounded
    change W.Shows s .leaf b (W.charge s b)
    dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
    dsimp only at ht
    cases k <;> try contradiction
    cases ht with
    | stop h =>
      cases ex with
      | stop ok => exact (Rules.shows_leaf h bounded).mpr ⟨ok,rfl⟩
  | unary t he hx ih =>
    specialize ih (Ordinary.node_rectangle (forget_valid hx)).1
    obtain ⟨⟨⟨⟨s,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q k = .unary _ at he
    change s.lo.val ≤ s.hi.val at bounded
    dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
    dsimp only at ht
    cases k <;> try contradiction
    cases he
    cases ht with
    | step i a v h =>
      cases ex with
      | step ok =>
        change W.Shows s .leaf _ (W.charge s _ + _)
        rw [Rules.Shows] at ih
        rw [ih.2,add_zero]
        exact (Rules.shows_leaf h bounded).mpr ⟨ok,rfl⟩
    | left v h l u =>
      cases ex with
      | left ok =>
        change W.Shows s (.node (s.hi.val+1) _ .gap) _ (W.charge s _ + _)
        rw [Rules.Shows] at ih
        dsimp only at ih
        rw [l,u] at ih
        exact (Rules.shows_node h bounded).mpr ⟨_,_,_,_,_,rfl,ok,ih,.gap,by rw [add_zero]; rfl⟩
    | right v h l u =>
      cases ex with
      | right ok =>
        change W.Shows s (.node s.lo.val .gap _) _ (W.charge s _ + _)
        rw [Rules.Shows] at ih
        dsimp only at ih
        rw [l,u] at ih
        exact (Rules.shows_node h bounded).mpr ⟨_,_,_,_,_,rfl,ok,.gap,ih,by rw [zero_add]; rfl⟩
  | split t he hx hy ih ih' =>
    specialize ih (Ordinary.node_rectangle (forget_valid hx)).1
    specialize ih' (Ordinary.node_rectangle (forget_valid hy)).1
    obtain ⟨⟨⟨⟨s,m,k⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q k = .split _ _ at he
    change s.lo.val ≤ s.hi.val at bounded
    dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
    dsimp only at ht
    cases k <;> try contradiction
    cases he
    cases ht with
    | split i a v u h hu l r j j' =>
      cases ex with
      | split ok =>
        change W.Shows s (.node (i.val+1) _ _) _ (W.charge s _ + (_ + _))
        rw [Rules.Shows] at ih ih'
        dsimp only at ih ih'
        rw [l,j,Fin.val_castSucc] at ih
        rw [hu,r,j',Fin.val_succ] at ih'
        exact (Rules.shows_node h bounded).mpr ⟨_,_,_,_,_,rfl,ok,ih,ih',rfl⟩

theorem sound {z : Flow.Tree (Tuple P X δ H D W)} (h : (grammar P X δ H D W).Accepted z) :
    (Ordinary.grammar P X δ H D).Accepted (forget z) ∧
      W.Accepts (Ordinary.erase (forget z)) n H (z.total price) := by
  have hr := read h.2
  obtain ⟨⟨hh,hl,hu,_⟩,b,hb,hroot⟩ := h.1
  rw [hb,Rules.Shows,hh,hl,hu,Fin.val_zero,Fin.val_last] at hr
  exact ⟨forget_accepted h,b,hroot,hr⟩

end
end IntervalSums.Decorated
