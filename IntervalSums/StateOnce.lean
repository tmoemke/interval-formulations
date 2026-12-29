/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OccurrenceOnce

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State uniqueness and child incidence in the shifted grammar

A predicate supported on tuples with a fixed projected source counts
at most once. The proof uses the physical interval to separate branches
and the ordinary order to separate ancestors. Child incidence holds
in every valid derivation, with no finiteness hypothesis on the grammar.
-/
namespace IntervalSums.Flow
noncomputable section

variable {S T : Type}

namespace Tree

theorem total_add (y : Tree T) (f g : T → ℝ) :
    y.total (fun t => f t + g t) = y.total f + y.total g := by
  induction y <;> simp only [total, *] <;> ring

variable [DecidableEq T]

theorem count_nonneg (y : Tree T) (v : T) : 0 ≤ y.count v :=
  y.total_nonneg fun _ => by split <;> norm_num

theorem count_leaf_pos {t v : T} : 0 < (leaf t).count v ↔ t = v := by
  by_cases e : t = v <;> simp [count,total,e]

theorem count_unary_pos {t v : T} {y : Tree T} :
    0 < (unary t y).count v ↔ t = v ∨ 0 < y.count v := by
  change 0 < (if t = v then (1:ℝ) else 0) + y.count v ↔ _
  by_cases e : t = v
  · rw [if_pos e]
    exact iff_of_true (add_pos_of_pos_of_nonneg one_pos (y.count_nonneg v)) (Or.inl e)
  · simp [e]

theorem count_split_pos {t v : T} {y z : Tree T} :
    0 < (split t y z).count v ↔ t = v ∨ 0 < y.count v ∨ 0 < z.count v := by
  change 0 < (if t = v then (1:ℝ) else 0) + (y.count v + z.count v) ↔ _
  have hy := y.count_nonneg v
  have hz := z.count_nonneg v
  by_cases e : t = v
  · exact iff_of_true (by rw [if_pos e]; linarith) (Or.inl e)
  · rw [if_neg e,zero_add,or_iff_right e]
    constructor
    · intro h
      by_cases h' : 0 < y.count v
      · exact Or.inl h'
      · exact Or.inr (by linarith)
    · rintro (h|h) <;> linarith

theorem count_top_pos (y : Tree T) : 0 < y.count y.top := by
  cases y
  · exact count_leaf_pos.mpr rfl
  · exact count_unary_pos.mpr (Or.inl rfl)
  · exact count_split_pos.mpr (Or.inl rfl)

end Tree

namespace System.Valid

variable {G : System S T} [DecidableEq T] {s : S} {y : Tree T}
    {v : T} {u : S}

/-- Every outgoing occurrence has a tuple in the same derivation,
including the sole child of a unary node. -/
theorem child_exists (hy : G.Valid s y) (hv : 0 < y.count v) (he : (G.kids v).Has u) :
    ∃ w, 0 < y.count w ∧ G.src w = u := by
  induction hy with
  | leaf t e =>
    obtain rfl := Tree.count_leaf_pos.mp hv
    rw [e] at he
    exact he.elim
  | unary t e h ih =>
    rcases Tree.count_unary_pos.mp hv with rfl|hp
    · rw [e] at he
      exact ⟨_,Tree.count_unary_pos.mpr (Or.inr (Tree.count_top_pos _)),h.top.trans he⟩
    · obtain ⟨w,hw,hs⟩ := ih hp
      exact ⟨w,Tree.count_unary_pos.mpr (Or.inr hw),hs⟩
  | split t e h h' ih ih' =>
    rcases Tree.count_split_pos.mp hv with rfl|hp|hp
    · rw [e] at he
      rcases he with he|he
      · exact ⟨_,Tree.count_split_pos.mpr (Or.inr (Or.inl (Tree.count_top_pos _))),h.top.trans he⟩
      · exact ⟨_,Tree.count_split_pos.mpr (Or.inr (Or.inr (Tree.count_top_pos _))),h'.top.trans he⟩
    · obtain ⟨w,hw,hs⟩ := ih hp
      exact ⟨w,Tree.count_split_pos.mpr (Or.inr (Or.inl hw)),hs⟩
    · obtain ⟨w,hw,hs⟩ := ih' hp
      exact ⟨w,Tree.count_split_pos.mpr (Or.inr (Or.inr hw)),hs⟩

end System.Valid
end
end IntervalSums.Flow

namespace IntervalSums.Ordinary
open Flow Flow.System Classical
noncomputable section

variable {n H D : ℕ} {S A I Z U T : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {G : System U T} (p : Projection G (grammar P X δ H D))

private def spanRule (s : State n H D S) : Branch (State n H D S) → Prop
  | .leaf => s.lo.val = s.hi.val
  | .unary v => s.lo.val ≤ v.lo.val ∧ s.hi.val = v.hi.val
  | .split v w => s.lo.val = v.lo.val ∧ s.hi.val = w.hi.val ∧ v.hi.val < w.lo.val

private theorem span_rule (t : Tuple P X δ H D) : spanRule (src t) (kids t) := by
  obtain ⟨⟨s,a,b⟩,ht⟩ := t
  change spanRule s b
  change Rule P X δ s a b at ht
  cases ht with
  | stop _ eq => exact congrArg Fin.val eq
  | left _ _ l r | right _ _ l r => simp [spanRule,l,r]
  | step _ _ _ _ low _ _ _ l r => simp [spanRule,low,l,r]
  | split _ _ _ _ _ _ l r j j' => simp [spanRule,l,r,j,j']

private def located (q s : State n H D S) (a : ℝ) :=
  s.lo.val ≤ s.hi.val ∧ (a = 0 ∨ a = 1 ∧
    s.lo.val ≤ q.lo.val ∧ q.lo.val ≤ s.hi.val ∧ q.order ≤ s.order)

variable {s : U} {y : Flow.Tree T} (Q : T → Prop) [DecidablePred Q]
    (q : State n H D S) (hq : ∀ t, Q t → p.state (G.src t) = q)

include hq in
private theorem locate_predicate (hy : G.Valid s y) :
    located q (p.state s) (y.total (fun t => if Q t then 1 else 0)) := by
  induction hy with
  | leaf t e =>
    have hk : kids (p.tuple t) = .leaf := (p.kids t).trans (by rw [e]; rfl)
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    have hh := span_rule (p.tuple t)
    rw [hk,hs,spanRule] at hh
    simp only [located,Flow.Tree.total]
    by_cases h : Q t
    · rw [if_pos h,← hq t h]
      exact ⟨hh.le,Or.inr ⟨rfl,le_rfl,hh.le,le_rfl⟩⟩
    · exact ⟨hh.le,Or.inl (if_neg h)⟩
  | @unary t v e z _ ih =>
    have hk : kids (p.tuple t) = .unary (p.state v) := (p.kids t).trans (by rw [e]; rfl)
    have hd := down (p.tuple t) (p.state v) (by rw [hk]; rfl)
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    have hh := span_rule (p.tuple t)
    rw [hk,hs,spanRule] at hh
    rw [hs] at hd
    unfold located at ih ⊢
    rw [Flow.Tree.total]
    by_cases h : Q t
    · rw [← hq t h] at ih ⊢
      rw [if_pos h,ih.2.resolve_right (fun a => by omega),add_zero]
      exact ⟨by omega,Or.inr ⟨rfl,le_rfl,by omega,le_rfl⟩⟩
    rw [if_neg h,zero_add]
    exact ⟨by omega,ih.2.imp_right fun a => ⟨a.1,by omega,by omega,by omega⟩⟩
  | @split t v u e y z _ _ ih ih' =>
    have hk : kids (p.tuple t) = .split (p.state v) (p.state u) :=
      (p.kids t).trans (by rw [e]; rfl)
    have hl := down (p.tuple t) (p.state v) (by rw [hk]; exact Or.inl rfl)
    have hr := down (p.tuple t) (p.state u) (by rw [hk]; exact Or.inr rfl)
    have hs : src (p.tuple t) = p.state (G.src t) := p.src t
    have hh := span_rule (p.tuple t)
    rw [hk,hs,spanRule] at hh
    rw [hs] at hl hr
    unfold located at ih ih' ⊢
    rw [Flow.Tree.total]
    refine ⟨by omega,?_⟩
    by_cases h : Q t
    · rw [← hq t h] at ih ih' ⊢
      rw [if_pos h,ih.2.resolve_right (fun a => by omega),
        ih'.2.resolve_right (fun a => by omega),zero_add,add_zero]
      exact Or.inr ⟨rfl,le_rfl,by omega,le_rfl⟩
    rw [if_neg h,zero_add]
    rcases ih.2 with l|l <;> rcases ih'.2 with r|r
    · exact Or.inl (by rw [l,r,zero_add])
    · exact Or.inr ⟨by rw [l,zero_add,r.1],by omega,by omega,by omega⟩
    · exact Or.inr ⟨by rw [r,add_zero,l.1],by omega,by omega,by omega⟩
    · omega

include hq in
/-- A fixed ordinary source can host at most one tuple, even if its
extra annotations and its choice of outgoing transition are arbitrary. -/
theorem once_predicate (hy : G.Valid s y) :
    y.total (fun t => if Q t then 1 else 0) = 0 ∨
    y.total (fun t => if Q t then 1 else 0) = 1 :=
  (locate_predicate p Q q hq hy).2.imp_right And.left

variable [DecidableEq T] {v w : T}

include p in
theorem projected_source_unique (hy : G.Valid s y) (hv : 0 < y.count v)
    (hw : 0 < y.count w) (he : p.state (G.src v) = p.state (G.src w)) : v = w := by
  have one (u : T) (hu : 0 < y.count u) : y.count u = 1 :=
    (once_predicate p (· = u) (p.state (G.src u)) (fun _ h => by rw [h]) hy).resolve_left hu.ne'
  by_contra hn
  let Q t := t = v ∨ t = w
  have hq : ∀ t, Q t → p.state (G.src t) = p.state (G.src w) := by
    rintro t (rfl|rfl)
    · exact he
    · rfl
  have eq : y.total (fun t => if Q t then 1 else 0) = y.count v + y.count w := by
    unfold Flow.Tree.count
    rw [← Flow.Tree.total_add]
    apply congrArg (fun f => y.total f)
    funext t
    by_cases h : t = v
    · subst t
      simp [Q,hn]
    · simp [Q,h]
  rw [one v hv,one w hw] at eq
  rcases once_predicate p Q _ hq hy with h | h <;> linarith

include p in
theorem source_unique (hy : G.Valid s y) (hv : 0 < y.count v)
    (hw : 0 < y.count w) (he : G.src v = G.src w) : v = w :=
  projected_source_unique p hy hv hw (congrArg p.state he)

include p in
theorem child_unique (hy : G.Valid s y) (hv : 0 < y.count v)
    {u : U} (he : (G.kids v).Has u) :
    ∃! w, 0 < y.count w ∧ G.src w = u := by
  obtain ⟨w,hw,hs⟩ := hy.child_exists hv he
  exact ⟨w,⟨hw,hs⟩,fun _ h => source_unique p hy h.1 hw (h.2.trans hs.symm)⟩

end
end IntervalSums.Ordinary

namespace IntervalSums.TurnRead
open Classical Decorated
noncomputable section

set_option synthInstance.maxSize 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) (k : ℕ)
    (hε : 0 < ε) (hε' : ε ≤ 1) (ω : AcceptedWord P × Fin (2^V.H))
    {v w : Choice P V k} {u : State n V.H (Scale.digits ε) S (Fin (2^k))}

theorem ordinary_source_unique (hv : 0 < (pick P V k hε hε' ω).count v)
    (hw : 0 < (pick P V k hε hε' ω).count w) (he : (src v).1 = (src w).1) : v = w :=
  Ordinary.projected_source_unique (eraseProjection (rules k))
    (exact P V k hε hε' ω.1.property ω.2).choose_spec.1.2 hv hw he

theorem source_unique (hv : 0 < (pick P V k hε hε' ω).count v)
    (hw : 0 < (pick P V k hε hε' ω).count w) (he : src v = src w) : v = w :=
  Ordinary.source_unique (eraseProjection (rules k))
    (exact P V k hε hε' ω.1.property ω.2).choose_spec.1.2 hv hw he

theorem child_exists (hv : 0 < (pick P V k hε hε' ω).count v)
    (he : (kids v).Has u) :
    ∃ w, 0 < (pick P V k hε hε' ω).count w ∧ src w = u :=
  (exact P V k hε hε' ω.1.property ω.2).choose_spec.1.2.child_exists hv he

theorem child_unique (hv : 0 < (pick P V k hε hε' ω).count v)
    (he : (kids v).Has u) :
    ∃! w, 0 < (pick P V k hε hε' ω).count w ∧ src w = u :=
  Ordinary.child_unique (eraseProjection (rules k))
    (exact P V k hε hε' ω.1.property ω.2).choose_spec.1.2 hv he

/-- A tuple incident to the source port is the tuple itself. The two
outgoing ports use the same incidence statement as unary children. -/
theorem port_unique (hv : 0 < (pick P V k hε hε' ω).count v)
    {i : Flow.System.Port} (he : (base P V k).port v i = some u) :
    ∃! w, 0 < (pick P V k hε hε' ω).count w ∧ src w = u := by
  cases i with
  | source =>
    have hu : src v = u := Option.some.inj he
    exact ⟨v,⟨hv,hu⟩,fun _ h => source_unique P V k hε hε' ω h.1 hv (h.2.trans hu.symm)⟩
  | left | right =>
    apply child_unique P V k hε hε' ω hv
    simp only [Flow.System.port,base,grammar] at he
    cases hk : kids v <;> simp [hk,Flow.Branch.Has] at he ⊢ <;> simp [he]

end
end IntervalSums.TurnRead
