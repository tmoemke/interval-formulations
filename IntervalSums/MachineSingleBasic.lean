/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleFamily
public import IntervalSums.GramTestOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Constant and additive coordinates

An additive observation only reads one production at a time. Two
states distinguish the constant one from the accumulated sum.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

open Automaton
def one : Input Unit := ⟨[()],by simp,by simp⟩
def flags : Input Bool := ⟨[false,true],by simp,by rintro (_|_) <;> simp⟩

theorem Prepared.constant {c : ι → ℚ} (h : PT R x (fun i => ratField (c i))) :
    Prepared R x e (fun i => Automaton.constant (c i)) := by
  refine ⟨fun _ => one,fun _ _ => [],?_⟩
  exact {
    inj := fun _ _ _ _ => Subsingleton.elim _ _
    states := PT.const h.input _
    final := fun ix _ _ hy _ => hy.comp (h.pull ix)
    leaf := fun _ _ _ _ hy _ _ => PT.const hy.input (ratField 1)
    unary := fun _ _ _ _ _ hy _ _ _ => PT.const hy.input (ratField 1)
    split := fun _ _ _ _ _ _ hy _ _ _ _ => PT.const hy.input (ratField 1) }

def Observe (R : ι → ℕ) (x : ι → Tape) (e : (i : ι) → T i → Tape)
    (u : (i : ι) → T i → ℚ) : Prop :=
  ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (v : (i : κ) → T (ix i)),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => e (ix i) (v i)) →
    PT (R ∘ ix) y (fun i => ratField (u (ix i) (v i)))

theorem Prepared.additive {u : (i : ι) → T i → ℚ} (hx : Short R x)
    (h : Observe R x e u) : Prepared R x e (fun i => Automaton.additive (u i)) := by
  refine ⟨fun _ => flags,fun _ b => [b],?_⟩
  constructor
  · intro _ _ _ hab
    exact (List.cons.inj hab).1
  · exact PT.const hx _
  · intro κ _ _ q hy hq
    exact (hq.ite (PT.const hy.input (ratField 1)) (PT.const hy.input (ratField 0))).eq (fun i => by dsimp only [Automaton.additive]; cases q i <;> rfl)
  · intro κ ix y t q hy ht hq
    exact (hq.ite (h ix y t hy ht) (PT.const hy.input (ratField 1))).eq (fun i => by dsimp only [Automaton.additive]; cases q i <;> rfl)
  · intro κ ix y t q a hy ht hq ha
    have o := PT.const hy.input (ratField 1)
    have z := PT.const hy.input (ratField 0)
    exact (ha.ite (hq.ite o z) (hq.ite (h ix y t hy ht) o)).eq (fun i => by dsimp only [Automaton.additive]; cases q i <;> cases a i <;> rfl)
  · intro κ ix y t q a b hy ht hq ha hb
    have o := PT.const hy.input (ratField 1)
    have z := PT.const hy.input (ratField 0)
    have v := h ix y t hy ht
    exact (ha.ite (hb.ite z (hq.ite o z)) (hb.ite (hq.ite o z) (hq.ite v o))).eq
      (fun i => by dsimp only [Automaton.additive]; cases q i <;> cases a i <;> cases b i <;> rfl)

theorem Prepared.occurrences [∀ i, DecidableEq (T i)] {t : (i : ι) → T i}
    (h : PT R x (fun i => e i (t i))) (he : ∀ i, Function.Injective (e i)) :
    Prepared R x e (fun i => Automaton.occurrences (t i)) := by
  apply Prepared.additive h.input
  intro κ ix y v hy hv
  exact ((hv.same (hy.comp (h.pull ix))).ite (PT.const hy.input (ratField 1))
    (PT.const hy.input (ratField 0))).eq (fun i => by
      simp only [beq_iff_eq,(he (ix i)).eq_iff]
      split <;> rfl)

end IntervalSums.Machine.Single
