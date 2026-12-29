/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairTerminalRealize
public import IntervalSums.PairAddressCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Termination at the depth limit or an early physical leaf

The last scheduled list uses the ordinary slot ordering. A computation
ending early uses an empty selector domain even if the schedule would
have provided slots at the next depth. In both cases each private
terminal score has the prescribed one-address expectation.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Flow Flow.System Layout Draw Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n H D m M k r e q t d l : ℕ} {Ω K A S J Z X B F T : Type}
    {L : Layout n M k r e Ω K}

namespace Terminal

theorem last_source (p : LastInputs L X d l) (ω : Ω)
    (z : Draw X (Lengths.Chosen (2^d) d l) (Lengths.Fresh (2^d) d l) (2^d) d l)
    (i : Lengths.Fresh (2^d) d l) :
    ((last p).truth ω z).source (.inr i) = (last p).code ω (z.fresh i) := by
  letI := last_fresh d l
  rw [fresh]
  rfl

theorem early_source (p : EarlyInputs L X q t l) (ω : Ω)
    (z : Draw X Empty (Fin (slots q t l)) q t l) (i : Fin (slots q t l)) :
    ((early p).truth ω z).source ((early p).u.symm i) = (early p).code ω (z.fresh i) := by
  rw [fresh]
  rfl

end Terminal

namespace PairAddress

variable {P : Instance n A S J Z} {Y : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {w : Tuple P Y δ H D W} {s : State n H D S B}
    {x : Flow.Tree (Tuple P Y δ H D W)} (R : PairAddress P X)
    [Fintype Z] [Fintype X]

section Score

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child (2^d) t l j)] (p : PairInputs L X I C (2^d) t l)
    (ω : Ω) (a : Ordinary.State n H D S) (g : PairMarked X (2^d) l → ℝ)

theorem terminal_slot (i : Fin (slots (2^d) t l)) :
    (Draw.experiment (Law.pure false) (R.solo a) (2^d) t l).avg
      (fun z => g ((p.truth ω z).source (p.u.symm i))) =
      (R.localLaw a).avg (fun y => g (p.code ω y)) := by
  refine (pair_parent_law p.G₁ p.G₂ (p.x₁ ω) (p.x₂ ω) p.cut₁ p.cut₂ p.u
    (Law.pure false) (R.solo a) (R.solo_normal a) (fun y => g (y (p.u.symm i)))).trans ?_
  rw [R.solo_iid]
  exact Law.iid_marginal _ (show ((R.localLaw a).map (p.code ω)).Normal from R.law_normal _ _)
    (p.u.symm i) g

theorem terminal_score (ht : t ≤ d) :
    R.weight a * (Draw.experiment (Law.pure false) (R.solo a) (2^d) t l).avg
      (fun z => (Law.uniform (Fin (slots (2^d) t l))).avg
        (fun i => g ((p.truth ω z).source (p.u.symm i)))) =
      ∑ j, R.entry a.lo.val (a.hi.val+1) j * g (p.code ω (R.label j)) := by
  letI : Nonempty (Fin (slots (2^d) t l)) := ⟨⟨0,Lengths.positive ht l⟩⟩
  rw [Law.avg_comm]
  simp only [R.terminal_slot p ω a g, Law.avg_const _ (Law.uniform_normal _)]
  exact R.weighted _ _ (fun y => g (p.code ω y))

end Score

variable [Fintype F] (tag : State n H D S B → F) (ω : Ω)
    (f : Port → F) (hs : (src w).2 ≠ none)
    (htags : ∀ i u, (grammar P Y δ H D W).port w i = some u → tag u = f i)

/-- The last list is entirely fresh by the schedule itself. -/
def realizeLast (p : Terminal.LastInputs L X d l) (bound : d ≤ m)
    (pack : (Fin (slots (2^d) d l) → PairMarked X (2^d) l) → T) :=
  letI := Lengths.enough (2^d) d l
  R.realizeTerminal tag (Terminal.last p) ω f bound pack hs (le_refl d) (Or.inr rfl) htags

/-- At height zero an empty selector domain discards both artificial
outgoing lists. A zero-arc continuation still receives its tag. -/
def realizeEarly (p : Terminal.EarlyInputs L X (2^d) t l) (bound : t ≤ m)
    (ht : t ≤ d) (he : (src w).1.level.val = 0)
    (pack : (Fin (slots (2^d) t l) → PairMarked X (2^d) l) → T) :=
  letI : ∀ j, Nonempty (Empty ↪ Child (2^d) t l j) :=
    fun _ => ⟨Function.Embedding.ofIsEmpty⟩
  R.realizeTerminal tag (Terminal.early p) ω f bound pack hs ht (Or.inl he) htags

variable [DecidableEq (Tuple P Y δ H D W)]
    (hx : (grammar P Y δ H D W).Valid s x) (hw : 0 < x.count w)

def realizeLastAt (p : Terminal.LastInputs L X d l) (bound : d ≤ m)
    (pack : (Fin (slots (2^d) d l) → PairMarked X (2^d) l) → T) :=
  R.realizeLast (extend w f) ω f hs (extend_eq hx hw f) p bound pack

def realizeEarlyAt (p : Terminal.EarlyInputs L X (2^d) t l) (bound : t ≤ m)
    (ht : t ≤ d) (he : (src w).1.level.val = 0)
    (pack : (Fin (slots (2^d) t l) → PairMarked X (2^d) l) → T) :=
  R.realizeEarly (extend w f) ω f hs (extend_eq hx hw f) p bound ht he pack

end PairAddress
end
end IntervalSums.Upper.NamedKey.GridFit
