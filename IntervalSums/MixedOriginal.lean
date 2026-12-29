/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedSparse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Charging the original rule
A letter names an entire arc of the graph of reports. Since the graph
labels each arc by itself, the output of a product rule is fixed before
enumerating its plans. This includes the signed penalty.
-/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive.Cap CutPaths MixedTransfer
noncomputable section

variable {V G I : Type} {n B : ℕ} {X : Input V G I n}
    [Fintype I] [DecidableEq I] {P : Config n} {ε : ℝ} {T : Tables Unit I}
    {D : Listing ((layout X B).expand P)} {q : ℕ} {μ : I → ℝ}

abbrev ShortRule (B : ℕ) (X : Input V G I n) (P : Config n) (ε : ℝ)
    (T : Tables Unit I) (D : Listing ((layout X B).expand P)) (q : ℕ) :=
  JointRule X (short B X P ε T D) ε T q

def originalPart (D : Listing ((layout X B).expand P)) (q : ℕ)
    (ε : ℝ) (T : Tables Unit I) :
    State D.Node (Vert V n B) ⊕ Letter G n B → Node X B ⊕ Letter G n B :=
  Layout.forget ∘ D.erase ∘ CutCommonWord.forget (X.reports B q ε T)

theorem originalParts (t : ShortRule B X P ε T D q) :
    ((short_gram B X P ε T D q).parts t).map (originalPart D q ε T) =
      parts t.1.val.val.1 := by
  rw [originalPart,← List.map_map,← List.map_map]
  rw [show ((short_gram B X P ε T D q).parts t).map
    (CutCommonWord.forget (X.reports B q ε T)) = D.parts t.1 from
      forget_emit _ _ _ _,D.erase_parts]
  exact Layout.forget_decorate _ _

theorem original_output {M : Type} [AddCommMonoid M] (t : ShortRule B X P ε T D q)
    (f : D.Arc → M) (g : Letter G n B → M) :
    output D.grammar (X.reports B q ε T) f g t =
      f t.1 + fees g (parts t.1.val.val.1) := by
  rw [← originalParts t]
  simp only [output,fees,List.map_map]
  congr 3
  funext x
  cases x <;> rfl

def value (ε : ℝ) (T : Tables Unit I) (μ : I → ℝ) (r : Act X B) :=
  (∑ i, μ i * estimate ε T i r) - fees (X.readPrice ε T μ) (parts r)

theorem original_price (t : ShortRule B X P ε T D q) :
    penalized (short_out B X P ε T D q μ) μ t = value ε T μ t.1.val.val.1 := by
  unfold penalized value
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    change output D.grammar (X.reports B q ε T) _ _ t = _
    rw [original_output]
    change estimate ε T i t.1.val.val.1 + fees (0 : Letter G n B → ℝ)
      (parts t.1.val.val.1) = _
    have hz (ps : List (Node X B ⊕ Letter G n B)) :
        fees (0 : Letter G n B → ℝ) ps = 0 := by
      induction ps with
      | nil => rfl
      | cons a _ ih => cases a <;> simp [fees] at * <;> assumption
    rw [hz,add_zero]
  · change output D.grammar (X.reports B q ε T) 0 (X.readPrice ε T μ) t = _
    rw [original_output,Pi.zero_apply,zero_add]

end
end IntervalSums.MixedPivot
