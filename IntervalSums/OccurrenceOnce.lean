/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnReadLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An interval tuple occurs at most once

The physical spans of the children of a split are disjoint. Along a
single branch the ordinary order strictly decreases, including the
zero-arc refinement at height zero. The same proof applies to every
enlargement with a projection to the ordinary grammar.
-/
namespace IntervalSums.Ordinary
open Flow Flow.System Classical
noncomputable section

variable {n H D : ℕ} {S A I Z U T : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (t : Tuple P X δ H D)

private theorem on_leaf (h : kids t = .leaf) : (src t).lo.val = (src t).hi.val := by
  obtain ⟨⟨s,m,k⟩,ht⟩ := t
  change k = _ at h
  subst k
  dsimp only at ht
  cases ht with
  | stop _ eq => exact congrArg Fin.val eq

private theorem on_unary (v : State n H D S) (h : kids t = .unary v) :
    (src t).lo.val ≤ v.lo.val ∧ (src t).hi.val = v.hi.val := by
  obtain ⟨⟨s,m,k⟩,ht⟩ := t
  change k = _ at h
  subst k
  dsimp only at ht
  change s.lo.val ≤ _ ∧ s.hi.val = _
  cases ht with
  | left _ _ l u | right _ _ l u => simp [l,u]
  | step i a _ _ low _ _ _ l u => simp [low,l,u]

private theorem on_split (v w : State n H D S) (h : kids t = .split v w) :
    (src t).lo.val = v.lo.val ∧ (src t).hi.val = w.hi.val ∧ v.hi.val < w.lo.val := by
  obtain ⟨⟨s,m,k⟩,ht⟩ := t
  change k = _ at h
  subst k
  dsimp only at ht
  change s.lo.val = _ ∧ s.hi.val = _ ∧ _
  cases ht with
  | split _ _ _ _ _ _ l r j j' => simp [l,r,j,j']

variable {G : System U T} (p : Projection G (grammar P X δ H D))
    [DecidableEq T] (w : T)

private def inside (s : State n H D S) (a : ℝ) :=
  s.lo.val ≤ s.hi.val ∧ (a = 0 ∨ a = 1 ∧
    s.lo.val ≤ (src (p.tuple w)).lo.val ∧ (src (p.tuple w)).lo.val ≤ s.hi.val ∧
    (src (p.tuple w)).order ≤ s.order)

private theorem locate {s : U} {y : Flow.Tree T} (h : G.Valid s y) :
    inside p w (p.state s) (y.count w) := by
  induction h with
  | leaf t he =>
    have hk : kids (p.tuple t) = .leaf := (p.kids t).trans (by rw [he]; rfl)
    have hh := on_leaf _ hk
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    rw [← hs]
    simp only [inside,Flow.Tree.count,Flow.Tree.total]
    split <;> subst_vars <;> simp_all
  | @unary t v he z _ ih =>
    have hk : kids (p.tuple t) = .unary (p.state v) := (p.kids t).trans (by rw [he]; rfl)
    have hh := on_unary _ _ hk
    have hd := down (p.tuple t) (p.state v) (by rw [hk]; rfl)
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    rw [← hs]
    change inside _ _ _ ((if t = w then 1 else 0) + z.count w)
    unfold inside at ih ⊢
    by_cases h : t = w
    · subst t
      have hz : z.count w = 0 := ih.2.resolve_right fun a => by omega
      simp only [hz,add_zero]
      exact ⟨by omega,Or.inr ⟨rfl,le_rfl,by omega,le_rfl⟩⟩
    rw [if_neg h,zero_add]
    exact ⟨by omega,ih.2.imp_right fun a => ⟨a.1,by omega,by omega,by omega⟩⟩
  | @split t v u he y z _ _ hy hz =>
    have hk : kids (p.tuple t) = .split (p.state v) (p.state u) :=
      (p.kids t).trans (by rw [he]; rfl)
    have hh := on_split _ _ _ hk
    have hl := down (p.tuple t) (p.state v) (by rw [hk]; exact Or.inl rfl)
    have hr := down (p.tuple t) (p.state u) (by rw [hk]; exact Or.inr rfl)
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    rw [← hs]
    change inside _ _ _ ((if t = w then 1 else 0) + (y.count w + z.count w))
    unfold inside at hy hz ⊢
    refine ⟨by omega,?_⟩
    by_cases h : t = w
    · subst t
      rw [if_pos rfl,hy.2.resolve_right (fun a => by omega),
        hz.2.resolve_right (fun a => by omega),zero_add,add_zero]
      exact Or.inr ⟨rfl,le_rfl,by omega,le_rfl⟩
    rw [if_neg h,zero_add]
    rcases hy.2 with ly|ly <;> rcases hz.2 with rz|rz
    · exact Or.inl (by rw [ly,rz,zero_add])
    · exact Or.inr ⟨by rw [ly,zero_add,rz.1],by omega,by omega,by omega⟩
    · exact Or.inr ⟨by rw [rz,add_zero,ly.1],by omega,by omega,by omega⟩
    · omega

include p in
theorem once {y : Flow.Tree T} (h : G.Accepted y) : y.count w = 0 ∨ y.count w = 1 :=
  (locate p w h.2).2.imp_right And.left

end
end IntervalSums.Ordinary

namespace IntervalSums.TurnRead
open Classical
noncomputable section

variable {n k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (z : AcceptedWord P × Fin (2^V.H))
    (v : Choice P V k)

theorem pick_once : (pick P V k hε hε' z).count v = 0 ∨
    (pick P V k hε hε' z).count v = 1 :=
  Ordinary.once (eraseProjection (rules k)) v
    (exact P V k hε hε' z.1.property z.2).choose_spec.1

theorem occupied (h : 0 < (pick P V k hε hε' z).count v) :
    (pick P V k hε hε' z).count v = 1 :=
  (pick_once P V hε hε' z v).resolve_left h.ne'

end
end IntervalSums.TurnRead
