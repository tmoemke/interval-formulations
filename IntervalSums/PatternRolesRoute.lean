/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesEdge
public import IntervalSums.TurnRead
public import IntervalSums.FlowObserve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# List indices at the three ports of an occupied tuple

Only occupied tuples are needed in the context realization.
Validity supplies ordered physical intervals even at a genuine
split, where neither child's width can be read from its sibling.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Schedule
open Classical Decorated Flow Flow.System
noncomputable section

private theorem valid_children {R T : Type} {G : System R T} {s : R} {x : Flow.Tree T}
    [DecidableEq T] (hx : G.Valid s x) {t : T} (ht : 0 < x.count t) :
    ∀ v, (G.kids t).Has v → ∃ y, G.Valid v y := by
  induction hx with
  | leaf a he =>
    by_cases h : a = t
    · subst a
      simp [he,Branch.Has]
    · simp [Flow.Tree.count,Flow.Tree.total,h] at ht
  | @unary a v he y hy ih =>
    by_cases h : a = t
    · subst a
      rw [he]
      intro u hu
      change v = u at hu
      subst u
      exact ⟨_,hy⟩
    · apply ih
      simpa only [Flow.Tree.count,Flow.Tree.total,if_neg h,zero_add] using ht
  | @split a v u he y z hy hz ih jh =>
    by_cases h : a = t
    · subst a
      rw [he]
      intro w hw
      rcases hw with rfl|rfl
      · exact ⟨_,hy⟩
      · exact ⟨_,hz⟩
    · have hp : 0 < y.count t + z.count t := by
        simpa only [Flow.Tree.count,Flow.Tree.total,if_neg h,zero_add] using ht
      rcases lt_or_ge 0 (y.count t) with h'|h'
      · exact ih h'
      · exact jh (by linarith)

variable {n H D K : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {t : Tuple P X δ H D W} {v s : State n H D S B} {turn : B → Fin (2^K)}

/-- There is no child label in a zero-arc refinement. On a labeled
child the remembered suffix takes one turn in its actual direction. -/
def Follows (turn : B → Fin (2^K)) (v s : State n H D S B) : Prop :=
  ∀ c, v.2 = some c → ∃ b a, s.2 = some b ∧ turn c = Turns.descend (turn b) a

theorem geometry (hw : TurnRead.Carries W turn)
    (ho : ∀ u, (kids t).Has u → u.1.lo.val ≤ u.1.hi.val)
    (hv : (kids t).Has v) : Below v (src t) ∧ Follows turn v (src t) := by
  obtain ⟨⟨⟨⟨s,a,k⟩,ht⟩,b,p,q⟩,he⟩ := t
  change Ordinary.Rule _ _ _ s a k at ht
  change Extra W s a k b p q at he
  change (pair p q k).Has v at hv
  change ∀ u, (pair p q k).Has u → u.1.lo.val ≤ u.1.hi.val at ho
  change Below v (s,b) ∧ Follows turn v (s,b)
  cases ht with
  | stop => exact hv.elim
  | step =>
    cases he
    change (_,none) = v at hv
    subst v
    simp [Below,Follows]
  | left v' h l r =>
    cases he with
    | @left _ b p ok =>
      change (v',some p) = v at hv
      subst v
      refine ⟨by simp [Below,h,l,r],?_⟩
      intro c hc
      cases hc
      rw [h] at ok
      exact ⟨b,false,rfl,(hw.next ok).1 _ rfl⟩
  | right v' h l r =>
    cases he with
    | @right _ b p ok =>
      change (v',some p) = v at hv
      subst v
      refine ⟨by simp [Below,h,l,r],?_⟩
      intro c hc
      cases hc
      rw [h] at ok
      exact ⟨b,true,rfl,(hw.next ok).2 _ rfl⟩
  | split i a x y h hu l r j j' =>
    cases he with
    | @split _ _ _ _ b p q ok =>
      have hx := ho (x,some p) (Or.inl rfl)
      have hy := ho (y,some q) (Or.inr rfl)
      change x.lo.val ≤ x.hi.val at hx
      change y.lo.val ≤ y.hi.val at hy
      rw [h] at ok
      rcases hv with rfl|rfl
      · refine ⟨?_,?_⟩
        · simp only [Below,h,l,r,j,j',Fin.val_castSucc,Fin.val_succ] at *
          simp
          omega
        · intro c hc
          cases hc
          exact ⟨b,false,rfl,(hw.next ok).1 _ rfl⟩
      · refine ⟨?_,?_⟩
        · simp only [Below,h,hu,l,r,j,j',Fin.val_castSucc,Fin.val_succ] at *
          simp
          omega
        · intro c hc
          cases hc
          exact ⟨b,true,rfl,(hw.next ok).2 _ rfl⟩

variable [DecidableEq (Tuple P X δ H D W)] {x : Flow.Tree (Tuple P X δ H D W)}

theorem occupied (hw : TurnRead.Carries W turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (hv : (kids t).Has v) :
    Below v (src t) ∧ Follows turn v (src t) := by
  refine geometry hw (fun u hu => ?_) hv
  obtain ⟨_,hy⟩ := valid_children hx ht u hu
  exact (Ordinary.node_rectangle (forget_valid hy)).1

omit [DecidableEq (Tuple P X δ H D W)] in
theorem port_cases (i : Port) (hi : (grammar P X δ H D W).port t i = some v) :
    src t = v ∨ (kids t).Has v := by
  cases i with
  | source => exact Or.inl (Option.some.inj hi)
  | left | right =>
    right
    simp only [System.port,grammar] at hi
    cases hk : kids t <;> simp [hk,Branch.Has] at hi ⊢ <;> simp [hi]

omit [DecidableEq (Tuple P X δ H D W)] in
private theorem separate {u : State n H D S B} (he : kids t = .split v u) :
    v.1.hi.val < u.1.lo.val := by
  obtain ⟨⟨⟨⟨s,a,k⟩,ht⟩,b,p,q⟩,he'⟩ := t
  change Ordinary.Rule _ _ _ s a k at ht
  change pair p q k = .split v u at he
  cases ht with
  | stop | step | left | right => cases he
  | split i a x y h hu l r j j' =>
    cases he
    simp [j,j']

/-- In a valid derivation the two children of a split are disjoint.
Strict descent separates both children from the source. -/
theorem distinct_ports (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) {i j : Port}
    (hi : (grammar P X δ H D W).port t i = some v)
    (hj : (grammar P X δ H D W).port t j = some v) : i = j := by
  have hs : ¬ (kids t).Has (src t) :=
    fun h => lt_irrefl _ (Decorated.down t _ h)
  have hd : ∀ a b, kids t = .split a b → a ≠ b := by
    rintro a _ he rfl
    have hc : (kids t).Has a := by rw [he]; exact Or.inl rfl
    obtain ⟨_,hy⟩ := valid_children hx ht a hc
    exact (separate he).not_ge (Ordinary.node_rectangle (forget_valid hy)).1
  cases i <;> cases j <;> try rfl
  all_goals
    simp only [System.port,grammar] at hi hj
    cases hk : kids t <;> simp [hk,Branch.Has] at hi hj hs hd <;> grind

end
end IntervalSums.Upper.NamedKey.PatternRoles.Schedule
