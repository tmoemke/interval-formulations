/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable sums over the boundary counts

The state type enumerates all monotone lists and the three states
tracking the selected subtree. Changing from the structural enumeration
to this efficient one preserves the test itself.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational
open Finset Comparison.Pivot.Band Signed.Gram Flow Flow.TreeGram.Automaton Decorated

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (a : ℕ) (r : Fin (n+1)) (h l o : ℕ)

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)
abbrev Sequences (a b : ℕ) := ListCode.Lists b ((perfect a).size+1)

def batch (b : ℕ) (gate : Sequences a b → ℚ) (factor : Sequences a b → ℕ → ℕ → ℚ) :
    Test TreeLabel :=
  letI : Fintype (Sequences a b) := Enumerate.Turn.alphabet (Enumerate.rows _ b)
  test (sumOf fun v : Sequences a b =>
    (descendantBatch r (h+l) (range (perfect a).size) (fun _ => l) (fun _ => o)
      (fun _ => a) (fun j => j+1) (factor v)).scale (gate v))

theorem batch_eq {b b' : ℕ} {gate : Sequences a b → ℚ} {gate' : Sequences a b' → ℚ}
    {factor : Sequences a b → ℕ → ℕ → ℚ} {factor' : Sequences a b' → ℕ → ℕ → ℚ}
    (hb : b = b') (hg : ∀ v w, HEq v w → gate v = gate' w)
    (hf : ∀ v w, HEq v w → ∀ i j, factor v i j = factor' w i j) :
    batch (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) a r h l o b gate factor =
    test (sumOf fun v : Sequences a b' =>
      (descendantBatch r (h+l) (range (perfect a).size) (fun _ => l) (fun _ => o)
        (fun _ => a) (fun j => j+1) (factor' v)).scale (gate' v)) := by
  subst b'
  rw [show gate = gate' from funext (fun v => hg v v HEq.rfl)]
  rw [show factor = factor' from funext (fun v =>
    funext (fun i => funext (hf v v HEq.rfl i)))]
  unfold batch
  rw [show Enumerate.Turn.alphabet (Enumerate.rows ((perfect a).size+1) b) =
    (inferInstance : Fintype (Sequences a b)) from Subsingleton.elim _ _]

end IntervalSums.Anchor.Subdivision.Slice.Rational

