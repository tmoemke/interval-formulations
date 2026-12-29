/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DecoratedSound

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Lifting annotations without changing an ordinary derivation

The extension works on the prescribed ordinary tree. Thus an automaton
path or other ordinary choice that matters elsewhere stays unchanged.
-/

namespace IntervalSums.Decorated
noncomputable section
variable {n H D : ℕ} {A S I Z B : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {s : Ordinary.State n H D S} {y : Flow.Tree (Ordinary.Tuple P X δ H D)}
    {b : Option B} {a : ℝ}

theorem lift (hy : (Ordinary.grammar P X δ H D).Valid s y)
    (ha : W.Shows s (Ordinary.erase y) b a) :
    ∃ z, (grammar P X δ H D W).Valid (s,b) z ∧ forget z = y ∧ z.total price = a := by
  have bounded := (Ordinary.node_rectangle hy).1
  induction hy generalizing b a with
  | leaf t he =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .leaf at he
    subst k
    change s.lo.val ≤ s.hi.val at bounded
    change W.Shows s .leaf b a at ha
    dsimp only at ht
    have valid := ht
    cases ht with
    | stop h =>
      obtain ⟨ok,eq⟩ := (Rules.shows_leaf h bounded).mp ha
      let t : Tuple P X δ H D W := ⟨(⟨(s,.stop,.leaf),valid⟩,b,none,none),.stop ok⟩
      exact ⟨.leaf t,.leaf t rfl,rfl,eq⟩
  | @unary t v he x hx ih =>
    have hv := (Ordinary.node_rectangle hx).1
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .unary _ at he
    subst k
    change s.lo.val ≤ s.hi.val at bounded
    dsimp only at ht
    have valid := ht
    cases ht with
    | step i c _ h _ _ _ hv' =>
      change W.Shows s .leaf b a at ha
      obtain ⟨ok,eq⟩ := (Rules.shows_leaf h bounded).mp ha
      obtain ⟨z,hz,hf,hp⟩ := ih (b := none) (a := 0) ⟨hv',rfl⟩ hv
      let t : Tuple P X δ H D W := ⟨(⟨(s,.take i c,.unary v),valid⟩,b,none,none),.step ok⟩
      refine ⟨.unary t z,.unary t rfl hz,?_,?_⟩
      · rw [forget,hf]
      · rw [Flow.Tree.total,hp,add_zero]; exact eq
    | left _ h l u =>
      change W.Shows s (.node (s.hi.val+1) (Ordinary.erase x) .gap) b a at ha
      obtain ⟨c,p,q,d,g,rfl,ok,hl,hr,eq⟩ := (Rules.shows_node h bounded).mp ha
      obtain ⟨rfl,rfl,_⟩ := hr.gap_info
      rw [← l,← u] at hl
      obtain ⟨p,rfl⟩ := hl.present (Nat.lt_succ_of_le hv)
      obtain ⟨z,hz,hf,hp⟩ := ih (b := some p) (a := d) hl hv
      let t : Tuple P X δ H D W :=
        ⟨(⟨(s,.left,.unary v),valid⟩,some c,some p,none),.left ok⟩
      refine ⟨.unary t z,.unary t rfl hz,?_,?_⟩
      · rw [forget,hf]
      · rw [add_zero] at eq
        rw [Flow.Tree.total,hp]
        exact eq
    | right _ h l u =>
      change W.Shows s (.node s.lo.val .gap (Ordinary.erase x)) b a at ha
      obtain ⟨c,p,q,g,d,rfl,ok,hl,hr,eq⟩ := (Rules.shows_node h bounded).mp ha
      obtain ⟨rfl,rfl,_⟩ := hl.gap_info
      rw [← l,← u] at hr
      obtain ⟨p,rfl⟩ := hr.present (Nat.lt_succ_of_le hv)
      obtain ⟨z,hz,hf,hp⟩ := ih (b := some p) (a := d) hr hv
      let t : Tuple P X δ H D W :=
        ⟨(⟨(s,.right,.unary v),valid⟩,some c,some p,none),.right ok⟩
      refine ⟨.unary t z,.unary t rfl hz,?_,?_⟩
      · rw [forget,hf]
      · rw [zero_add] at eq
        rw [Flow.Tree.total,hp]
        exact eq
  | @split t v u he x r hx hr ih ih' =>
    have hv := (Ordinary.node_rectangle hx).1
    have hu := (Ordinary.node_rectangle hr).1
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .split _ _ at he
    subst k
    change s.lo.val ≤ s.hi.val at bounded
    dsimp only at ht
    have valid := ht
    cases ht with
    | split i w _ _ h hu' l r' j j' =>
      change W.Shows s (.node (i.val+1) (Ordinary.erase x) (Ordinary.erase r)) b a at ha
      obtain ⟨c,p,q,d,g,rfl,ok,hleft,hright,eq⟩ := (Rules.shows_node h bounded).mp ha
      rw [← l,← show v.hi.val = i.val by rw [j,Fin.val_castSucc]] at hleft
      rw [← hu',← r',← show u.lo.val = i.val+1 by rw [j',Fin.val_succ]] at hright
      obtain ⟨p,rfl⟩ := hleft.present (Nat.lt_succ_of_le hv)
      obtain ⟨q,rfl⟩ := hright.present (Nat.lt_succ_of_le hu)
      obtain ⟨z,hz,hf,hp⟩ := ih (b := some p) (a := d) hleft hv
      obtain ⟨z',hz',hf',hp'⟩ := ih' (b := some q) (a := g) hright hu
      let t : Tuple P X δ H D W :=
        ⟨(⟨(s,.take i w,.split v u),valid⟩,some c,some p,some q),.split ok⟩
      refine ⟨.split t z z',.split t rfl hz hz',?_,?_⟩
      · rw [forget,hf,hf']
      · rw [Flow.Tree.total,hp,hp']
        exact eq

theorem complete (hy : (Ordinary.grammar P X δ H D).Accepted y)
    (ha : W.Accepts (Ordinary.erase y) n H a) :
    ∃ z, (grammar P X δ H D W).Accepted z ∧ forget z = y ∧ z.total price = a := by
  obtain ⟨b,hb,hb'⟩ := ha
  obtain ⟨hh,hl,hu,_⟩ := hy.1
  have hc : W.Shows ((Ordinary.grammar P X δ H D).src y.top) (Ordinary.erase y) (some b) a := by
    rwa [Rules.Shows,hh,hl,hu,Fin.val_zero,Fin.val_last]
  obtain ⟨z,hz,hf,hp⟩ := lift hy.2 hc
  refine ⟨z,?_,hf,hp⟩
  rw [Flow.System.Accepted,hz.top]
  exact ⟨⟨hy.1,b,rfl,hb⟩,hz⟩

end
end IntervalSums.Decorated
