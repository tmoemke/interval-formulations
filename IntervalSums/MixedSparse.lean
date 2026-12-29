/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedTheorem
public import IntervalSums.AdaptiveCapListing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The subgrammar printed by the capacity construction
The projection uses exactly the sparse grammar, including the same
product letters on every branch and every local reward.
-/
namespace IntervalSums.MixedPivot
open MixedService CutCommonWord Adaptive.Cap CutPaths MixedTransfer
noncomputable section

variable {V G I : Type} {n : ℕ} (B : ℕ) (X : Input V G I n)
    [Fintype I] [DecidableEq I] (P : Config n) (ε : ℝ) (T : Tables Unit I)
    (D : Listing ((layout X B).expand P)) (q : ℕ) (μ : I → ℝ)

def short : Selector D.Node D.Arc G I n B where
  gram := D.grammar
  served i := (selector B X P ε T).served i ∘ Subtype.val
  estimate i := (selector B X P ε T).estimate i ∘ Subtype.val

abbrev short_gram := joint X (short B X P ε T D) ε T q

abbrev short_out := out X (short B X P ε T D) ε T μ q

omit [DecidableEq I] in
theorem short_arity (t : D.Arc) : (D.grammar.parts t).length ≤ 3 := by
  change (D.parts t).length ≤ 3
  rw [← List.length_map (f := D.erase),D.erase_parts]
  simp only [Layout.expand,List.length_map]
  exact arity _

theorem short_emit {ts : List D.Arc} {x : X.Expanded B} {z : I → Bool} :
    Emission X (short B X P ε T D) ε T ts x z ↔
      Emission X (selector B X P ε T) ε T (ts.map Subtype.val) x z := by
  simp only [Emission,List.map_map,short]

theorem short_selects (hn : 0 < n) (hu : P.u = X.u) :
    Selects X (short B X P ε T D) ε T (P.C*P.h) := by
  have h : Selects X (selector B X P ε T) ε T (P.C*P.h) := selects hn hu
  constructor
  · intro ts x hd
    obtain ⟨z,hf,he⟩ := h.sound _ x (D.equivalent.mpr ⟨_,hd,rfl⟩)
    exact ⟨z,hf,(short_emit ..).mpr he⟩
  · intro x z hx
    obtain ⟨ts,d,he⟩ := h.complete x z hx
    obtain ⟨us,hd,rfl⟩ := D.equivalent.mp d
    exact ⟨us,hd,(short_emit ..).mpr he⟩

theorem short_realizes (hn : 0 < n) (hu : P.u = X.u) (hε : 0 < ε)
    (ht : X.Good B q ε μ T) :
    Realizes (X.problem (P.C*P.h)) (short_out B X P ε T D q μ)
      (short_gram B X P ε T D q) μ ε q :=
  (short_selects B X P ε T D hn hu).realizes hε ht

theorem short_steps {ts ws} (h : Accepted (short_gram B X P ε T D q) ts ws) :
    ts.length ≤ n+n+Fintype.card I := by
  have hD := (project h).1
  have hL := D.equivalent.mpr ⟨_,hD,rfl⟩
  simpa only [List.length_map] using num_rules (((layout X B).sound P hL).1)

end
end IntervalSums.MixedPivot
