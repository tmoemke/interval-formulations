/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateRules
public import IntervalSums.EnumerateTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deciding legality from local tests

Pattern matching checks the optional tags in transition order.
The root test needs only the supplied initial and final sets and
the tag of the proposed root.
-/
namespace IntervalSums.Enumerate
open Ordinary Decorated

set_option maxHeartbeats 800000
set_option synthInstance.maxSize 2048

variable {n H D m : ℕ} {S A I Z B : Type} (W : Rules B)

def decideEntry (lf : ∀ l u b, Decidable (W.leaf l u b)) (s : Ordinary.State n H D S) :
    ∀ x, Decidable (W.entry s x)
  | none => isTrue trivial
  | some b => lf _ _ b

def decideExtra (lf : ∀ l u b, Decidable (W.leaf l u b))
    (nd : ∀ e l j u b x y, Decidable (W.node e l j u b x y))
    (s : Ordinary.State n H D S) (a : Move n A) (v : Flow.Branch (Ordinary.State n H D S))
    (b x y : Option B) : Decidable (Extra W s a v b x y) := by
  cases a <;> cases v <;> try (apply isFalse; intro h; solve | cases h)
  all_goals
    cases x <;> cases y <;> try (apply isFalse; intro h; solve | cases h)
  all_goals
    try (refine @decidable_of_iff _ _ ⟨?_,?_⟩ (decideEntry W lf s b)
         · intro h; constructor; exact h
         · intro h; cases h; assumption)
  all_goals
    cases b <;> try (apply isFalse; intro h; solve | cases h)
  all_goals
    first
    | refine @decidable_of_iff _ _ ⟨fun h => Extra.left h,?_⟩ (nd _ _ _ _ _ _ _)
    | refine @decidable_of_iff _ _ ⟨fun h => Extra.right h,?_⟩ (nd _ _ _ _ _ _ _)
    | refine @decidable_of_iff _ _ ⟨fun h => Extra.split h,?_⟩ (nd _ _ _ _ _ _ _)
    intro h
    cases h
    assumption

variable (P : Instance n A S I Z) (X : Fin n → A → ℕ) (d : ℚ)

def decideLegal [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]
    (W : Rules (Protocol.Tag n m))
    (lf : ∀ l u b, Decidable (W.leaf l u b))
    (nd : ∀ e l j u b x y, Decidable (W.node e l j u b x y)) :
    DecidablePred (legal (H:=H) (D:=D) P X (d:ℝ) W) := fun p => by
  unfold legal
  letI := decideRule P X d p.1.1 p.1.2.1 p.1.2.2
  letI := decideExtra W lf nd p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
  infer_instance

def decideRoot [DecidablePred P.initial] [DecidablePred P.final] (δ : ℝ)
    (rt : DecidablePred W.root) : DecidablePred (Decorated.grammar P X δ H D W).root := by
  rintro ⟨s,_|b⟩
  · exact isFalse (fun ⟨_,_,h,_⟩ => by cases h)
  · change Decidable ((_ ∧ _ ∧ _ ∧ P.initial s.first ∧ P.final s.last) ∧
      ∃ a, some b = some a ∧ W.root a)
    have he : (∃ a, some b = some a ∧ W.root a) ↔ W.root b :=
      ⟨fun ⟨_,h,hb⟩ => (Option.some.inj h).symm ▸ hb,fun h => ⟨b,rfl,h⟩⟩
    rw [he]
    letI := rt b
    infer_instance

end IntervalSums.Enumerate

