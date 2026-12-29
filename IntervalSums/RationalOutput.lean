/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalPlan
public import IntervalSums.RationalJudge
public import IntervalSums.RationalPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational objective and solver

The executable grammar includes the exact rational evaluator, cast
to the specification type in the price field. The solver reads the
rational result directly for each tuple.
-/
namespace IntervalSums.Enumerate
open Protocol

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

def cost (c : Fin n → A → ℚ) (p : ℕ → ℕ → ℕ → Tag n m → ℚ)
    (t : Decorated.Tuple P X δ H D W) : ℚ :=
  (match Ordinary.move (Decorated.base t) with
    | .take i a => c i a
    | _ => 0) +
  (match (Decorated.src t).2 with
    | none => 0
    | some b =>
      let s := (Decorated.src t).1
      p s.level.val s.lo.val (s.hi.val+1) b)

omit [Fintype Z] in
theorem cost_eq (c : Fin n → A → ℚ) (p : ℕ → ℕ → ℕ → Tag n m → ℚ)
    (hp : ∀ e l u b, (p e l u b : ℝ) = W.price e l u b)
    (t : Decorated.Tuple P X δ H D W) :
    (cost c p t : ℝ) = Decorated.output (fun i a => c i a) t := by
  unfold cost Decorated.output Decorated.price Ordinary.emit
  rw [Rat.cast_add]
  congr 1
  · cases Ordinary.move (Decorated.base t) <;> simp
  · cases (Decorated.src t).2 <;> simp [Decorated.Rules.charge,hp]

def Solved [DecidableEq S] (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (W : Decorated.Rules (Tag n m)) (s : Input S) (a : Input A)
    (c : Fin n → A → ℚ) (res : Option (List A) × ℕ) : Prop :=
  ∃ (hD : 0 < D) (judge : Test P X δ H D W) (rt : Roots P X δ H D W)
    (f : Decorated.Tuple P X δ H D W → ℚ),
    (∀ t, (f t : ℝ) = Decorated.output (fun i a => c i a) t) ∧ res = execute hD s a judge rt f

namespace PriceData
variable (F : PriceData P L w)

def field (m : ℕ) : LocalPrice n m := fun e l u b => F.price m e l u b

theorem field_eq (m : ℕ) : localRules P L w m (F.field m) = rules P L w m :=
  localRules_eq _ _ (F.price_eq m)

variable [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]

def solve (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (hD : 0 < D)
    (s : Input S) (a : Input A) (c : Fin n → A → ℚ) : Option (List A) × ℕ :=
  execute hD s a (F.coords.judge X d m (F.field m))
    (roots X d m (F.field m)) (cost c (F.price m))

theorem solved (X : Fin n → A → ℕ) (d : ℚ) (m : ℕ) (hD : 0 < D)
    (s : Input S) (a : Input A) (c : Fin n → A → ℚ) :
    Solved P X (d:ℝ) H D (rules P L w m) s a c (F.solve X d m hD s a c) := by
  rw [← F.field_eq m]
  exact ⟨hD,F.coords.judge X d m (F.field m),roots X d m (F.field m),cost c (F.price m),
    cost_eq _ _ (fun _ _ _ _ => rfl),rfl⟩

end PriceData
end IntervalSums.Enumerate

