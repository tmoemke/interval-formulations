/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OrdinarySegment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a word and a permitted tree from a derivation

The proof joins two paths only across the one recorded split arc.
The auxiliary zero paths disappear from the rank tree, but each of their
letters still contributes once to every additive objective.
-/
namespace IntervalSums.Ordinary
open Truncation
noncomputable section

variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {s : State n H D S} {y : Flow.Tree (Tuple P X δ H D)}

theorem has_letter (hy : (grammar P X δ H D).Valid s y) :
    s.lo.val < s.hi.val → Nonempty A := by
  induction hy with
  | leaf t he =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .leaf at he
    subst k
    dsimp only at ht
    change s.lo.val < s.hi.val → _
    cases ht with
    | stop h eq => simp [eq]
  | unary t he _ ih =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .unary _ at he
    subst k
    dsimp only at ht
    change s.lo.val < s.hi.val → _
    cases ht with
    | step i a => exact fun _ => ⟨a⟩
    | left _ _ l u | right _ _ l u =>
      rw [← l,← u]
      exact ih
  | split t he _ _ _ _ =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .split _ _ at he
    subst k
    dsimp only at ht
    cases ht with
    | split i a => exact fun _ => ⟨a⟩

theorem reads (x₀ : Word n A) (hy : (grammar P X δ H D).Valid s y) :
    Reads P X δ s (erase y) (fun f => y.total (emit f)) := by
  induction hy with
  | leaf t he =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .leaf at he
    subst k
    dsimp only at ht
    cases ht with
    | stop h eq same g => exact Reads.stop x₀ h eq same g
  | unary t he _ ih =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .unary _ at he
    subst k
    dsimp only at ht
    cases ht with
    | step i a v h low inside g hv l u r arc zero =>
      exact ih.step i a h low inside g hv l u r arc zero
    | left v h l u f r g =>
      simp only [Flow.Tree.total,emit,zero_add]
      exact ih.left h l u f r g
    | right v h l u f r g =>
      simp only [Flow.Tree.total,emit,zero_add]
      exact ih.right h l u f r g
  | split t he _ _ ihL ihR =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .split _ _ at he
    subst k
    dsimp only at ht
    cases ht with
    | split i a v u h hu l r j j' f b arc check g =>
      exact ihL.split ihR i a h hu l r j j' f b arc check g

/-- Soundness needs no nonemptiness assumption on the alphabet. -/
theorem sound (hy : (grammar P X δ H D).Accepted y) :
    ∃ x : Word n A, P.Accepted x ∧ Marks.Tree.Permitted D δ (steps X x) n H (erase y) ∧
      ∀ f, y.total (emit f) = ∑ i, f i (x i) := by
  obtain ⟨⟨hh,hl,hu,hi,hf⟩,hv⟩ := hy
  have hw : Nonempty (Word n A) := by
    by_cases hn : 0 < n
    · obtain ⟨a⟩ := has_letter hv (by rw [hl,hu]; exact hn)
      exact ⟨fun _ => a⟩
    · exact ⟨fun i => (not_lt.mpr (Nat.eq_zero_of_not_pos hn).le
        (Nat.zero_lt_of_lt i.isLt)).elim⟩
  obtain ⟨x₀⟩ := hw
  obtain ⟨x,π,hx⟩ := reads x₀ hv
  refine ⟨x,⟨π,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [← hl,hx.first]
    exact hi
  · rw [← hu,hx.last]
    exact hf
  · intro i
    exact hx.arcs i (by rw [hl]; exact Nat.zero_le _) (by rw [hu]; exact i.isLt)
  · simpa only [hh,hl,hu,Fin.val_zero,Fin.val_last] using hx.shape
  · simpa only [hh,hl,hu,Fin.val_zero,Fin.val_last] using hx.checks
  · intro f
    simpa only [hl,hu,Fin.val_zero,Fin.val_last,segment_full] using hx.cost f

end
end IntervalSums.Ordinary
