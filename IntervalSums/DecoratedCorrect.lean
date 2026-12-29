/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DecoratedBuild

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact correspondence for local decorations

Decoration commutes with the ordinary letter output. In particular a
single run of the acyclic solver optimizes over all accepted words,
permitted rank trees, and feasible annotations at the same time.
-/

namespace IntervalSums.Decorated
noncomputable section
variable {n H D : ℕ} {A S I Z B : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

/-- Each child label is present exactly on a nonempty interval. -/
theorem Rules.Annotated.interval {T : Marks.Tree} {e l u : ℕ} {b : Option B} {a : ℝ}
    (h : W.Annotated T e l u b a) :
    l ≤ u ∧ (b = none ↔ l = u) ∧ (b.isSome ↔ l < u) := by
  cases h with
  | gap => simp
  | leaf lt | node lt => simp [lt,lt.le,lt.ne]

theorem Rules.Annotated.shape {T : Marks.Tree} {e l u : ℕ} {b : Option B} {a : ℝ}
    (h : W.Annotated T e l u b a) : T.Shape e l u := by
  induction h with
  | gap => exact rfl
  | leaf lt => exact lt
  | node lt _ hl hr ih ih' => exact ⟨lt,hl.interval.1,hr.interval.1,ih,ih'⟩

/-- Exact correspondence for a *specified* ordinary derivation, with
no positivity, finiteness or nonemptiness hypotheses. -/
theorem realizes_iff (y : Flow.Tree (Ordinary.Tuple P X δ H D)) (a : ℝ) :
    (∃ z, (grammar P X δ H D W).Accepted z ∧ forget z = y ∧
        ∀ f, z.total (output f) = y.total (Ordinary.emit f) + a) ↔
      (Ordinary.grammar P X δ H D).Accepted y ∧ W.Accepts (Ordinary.erase y) n H a := by
  constructor
  · rintro ⟨z,hz,rfl,hf⟩
    have eq := hf (fun _ _ => 0)
    rw [total_output] at eq
    rw [← add_left_cancel eq]
    exact sound hz
  · rintro ⟨hy,ha⟩
    obtain ⟨z,hz,he,hp⟩ := complete hy ha
    exact ⟨z,hz,he,fun f => by rw [total_output,he,hp]⟩

theorem decode {z : Flow.Tree (Tuple P X δ H D W)} (hz : (grammar P X δ H D W).Accepted z) :
    ∃ x : Word n A, P.Accepted x ∧
      Marks.Tree.Permitted D δ (Ordinary.steps X x) n H (Ordinary.erase (forget z)) ∧
      W.Accepts (Ordinary.erase (forget z)) n H (z.total price) ∧
      ∀ f, z.total (output f) = (∑ i, f i (x i)) + z.total price := by
  obtain ⟨hy,ha⟩ := sound hz
  obtain ⟨x,hx,hp,hf⟩ := Ordinary.sound hy
  exact ⟨x,hx,hp,ha,fun f => by rw [total_output,hf]⟩

theorem encode (hD : 0 < D) {x : Word n A} {T : Marks.Tree} {a : ℝ}
    (hx : P.Accepted x) (hp : Marks.Tree.Permitted D δ (Ordinary.steps X x) n H T)
    (ha : W.Accepts T n H a) :
    ∃ z, (grammar P X δ H D W).Accepted z ∧ Ordinary.erase (forget z) = T ∧
      z.total price = a ∧ ∀ f, z.total (output f) = (∑ i, f i (x i)) + a := by
  obtain ⟨y,hy,he,hf⟩ := Ordinary.complete (X := X) hD hx hp
  obtain ⟨z,hz,hz',hp'⟩ := complete (W := W) hy (by rwa [he])
  exact ⟨z,hz,by rw [hz',he],hp',fun f => by rw [total_output,hz',hf,hp']⟩

section Solver
variable [DecidableEq (State n H D S B)] [DecidablePred (grammar P X δ H D W).root]
    (f : Fin n → A → ℝ) (ts : List (Tuple P X δ H D W))

theorem solve_none_iff (hD : 0 < D) (hall : ∀ t, t ∈ ts) :
    ((grammar P X δ H D W).solve (output f) ts).answer = none ↔
      ¬ ∃ x T a, P.Accepted x ∧ Marks.Tree.Permitted D δ (Ordinary.steps X x) n H T ∧
        W.Accepts T n H a := by
  rw [Flow.System.solve_none_iff _ _ _ hall]
  apply not_congr
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,hp,ha,_⟩ := decode hz
    exact ⟨x,_,_,hx,hp,ha⟩
  · rintro ⟨x,T,a,hx,hp,ha⟩
    obtain ⟨z,hz,_⟩ := encode (X := X) hD hx hp ha
    exact ⟨z,hz⟩

theorem solve_optimal (hD : 0 < D) (hall : ∀ t, t ∈ ts)
    {z : Flow.Tree (Tuple P X δ H D W)} {r : ℝ}
    (ho : ((grammar P X δ H D W).solve (output f) ts).answer = some (z,r)) :
    ∃ x : Word n A, P.Accepted x ∧
      Marks.Tree.Permitted D δ (Ordinary.steps X x) n H (Ordinary.erase (forget z)) ∧
      W.Accepts (Ordinary.erase (forget z)) n H (z.total price) ∧
      (∑ i, f i (x i)) + z.total price = r ∧
      ∀ w T a, P.Accepted w → Marks.Tree.Permitted D δ (Ordinary.steps X w) n H T →
        W.Accepts T n H a → (∑ i, f i (w i)) + a ≤ r := by
  obtain ⟨hz,he,hm⟩ := (grammar P X δ H D W).solve_total (output f) ts hall ho
  obtain ⟨x,hx,hp,ha,hf⟩ := decode hz
  refine ⟨x,hx,hp,ha,(hf f).symm.trans he,?_⟩
  intro w T a hw ht hb
  obtain ⟨y,hy,_,_,hg⟩ := encode (X := X) hD hw ht hb
  rw [← hg f]
  exact hm y hy

theorem solve_visits_bound [Fintype S] [Fintype A] [Fintype B] (hD : 0 < D) (hn : ts.Nodup) :
    ((grammar P X δ H D W).solve (output f) ts).visits ≤
      Ordinary.tupleBound n H D (Fintype.card S) (Fintype.card A) * (Fintype.card B + 1)^3 := by
  classical
  rw [Flow.System.solve_visits]
  exact hn.length_le_card.trans (tuple_bound hD)

end Solver
end
end IntervalSums.Decorated
