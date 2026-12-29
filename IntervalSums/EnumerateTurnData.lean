/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateTurn

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable alphabets of the turn grammar

The update rule checks a single equality of recent turns per
present child. Missing children have no test.
-/
namespace IntervalSums.Enumerate.Turn
open TurnRead

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

def alphabet {B : Type} (e : Enumeration B) : Fintype B where
  elems := ⟨e.entries,e.nodup⟩
  complete b := e.listed b

variable {n H D k : ℕ} {S A I Z : Type}
    (P : Instance n A S I Z) (X : Fin n → A → ℕ) (d : ℚ)

def child (v : Fin (2^k)) (t : Option (Fin (2^k))) :
    Decidable (∀ a, t = some a → a = v) := by
  cases t with
  | none => exact isTrue (fun _ h => by cases h)
  | some b =>
    exact decidable_of_iff (b = v) ⟨fun h _ h' => (Option.some.inj h').symm.trans h,
      fun h => h b rfl⟩

def node (k e l j u : ℕ) (b : Fin (2^k)) (x y : Option (Fin (2^k))) :
    Decidable ((rules k).node e l j u b x y) := by
  letI := child (Turns.descend b false) x
  letI := child (Turns.descend b true) y
  dsimp only [rules]
  infer_instance

def root [DecidablePred P.initial] [DecidablePred P.final] (k : ℕ) :
    DecidablePred (Decorated.grammar P X (d:ℝ) H D (rules k)).root :=
  decideRoot _ P X (d:ℝ) (fun b => inferInstanceAs (Decidable (b = Turns.memory k 0)))

variable [DecidableEq S] [∀ i s a v, Decidable (P.transition i s a v)]

def judge (k : ℕ) : DecidablePred (legal (H:=H) (D:=D) P X (d:ℝ) (rules k)) := fun p => by
  letI := decideRule P X d p.1.1 p.1.2.1 p.1.2.2
  letI := decideExtra (rules k) (fun _ _ _ => isTrue trivial) (node k)
    p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2
  unfold legal
  infer_instance

def transitions (k : ℕ) (hD : 0 < D) (s : Input S) (a : Input A) :
    Fintype (Decorated.Tuple P X (d:ℝ) H D (rules k)) :=
  alphabet (tuples (judge P X d k) hD s a)

def vertices (n H k : ℕ) (hD : 0 < D) (s : Input S) :
    Fintype (Decorated.State n H D S (Fin (2^k))) :=
  alphabet (sources n H k hD s)

end IntervalSums.Enumerate.Turn

