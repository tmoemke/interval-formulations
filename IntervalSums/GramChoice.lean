/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramNeighbor
public import IntervalSums.GramRationalCert
public import IntervalSums.GramRationalDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing one of the two source choices

When both choices are possible the local choice takes precedence.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram Flow.TreeGram.Automaton Upper.NamedKey.GridFit
  TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    {R : RankData n H} {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i) (hh : h ≤ H+1)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

open Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions TurnRead.Physical

variable (u : Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (s v : Span n)
    (q : Fin (2^Full.cap m)) (b : Bool) (a : Option Bool)

def choose {J : Type} (p r : Test J) (o : Option Bool) : Test J :=
  match o with
  | some false => p
  | some true => p.minus.both r
  | none => p.minus.both r.minus

theorem choose_eval {J : Type} (p r : Test J) (x : Flow.Tree J)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (hp : p.eval x = if P then 1 else 0)
    (hr : r.eval x = if Q then 1 else 0) :
    (choose p r a).eval x =
      if (if P then some false else if Q then some true else none) = a then 1 else 0 := by
  by_cases h : P <;> by_cases i : Q <;> rcases a with _|(_|_) <;>
    simp [choose,hp,hr,h,i]

def cert (d : Fin (Full.cap m)) :=
  Raw.certAt T s.1.val (s.2.val+1) v.1.val (v.2.val+1) d M u.val

def selfTest (m : ℕ) : Test Tuple :=
  (sameTest t h u).times (if 0 < m ∧ cert u T M s v (Upper.NamedKey.PatternRoles.singleton m) then 1 else 0)

def otherTest : Test Tuple :=
  let d := Raw.lookup H m h q b
  (neighborTest t h u d b).times (if cert u T M s v d then 1 else 0)

def choiceTest : Test Tuple :=
  choose (selfTest t h u T M s v m) (otherTest t h u T M s v q b) a

variable [Fintype I] (E : Heights n I H) (ht : ∀ i, (T i : ℝ) = E.T h i)
    (hs : ends R h (R.index h u) = s) (hv : ends R h (R.index h t) = v)
    (hq : Turns.memory (Full.cap m) (R.index h t) = q) (hk : Full.cap m ≤ k)

include ht hs hv in
theorem cert_eq (d : Fin (Full.cap m)) :
    cert u T M s v d = true ↔ certAt R E h (R.index h t) u d M := by
  subst s v
  exact Raw.certAt_eq R E h T ht (R.index h t) u d M

include hx hr hh ht hs hv
open Classical

theorem self_value (m : ℕ) :
    (selfTest t h u T M s v m).eval y =
      if 0 < m ∧ R.index h u = R.index h t ∧
        certAt R E h (R.index h t) u (Upper.NamedKey.PatternRoles.singleton m) M
      then 1 else 0 := by
  rw [selfTest,Test.eval_times,same_value t h hx hr hh u]
  simp only [cert_eq t h u T M s v E ht hs hv]
  split_ifs <;> first | norm_num; done | exfalso; tauto

include hq hk in
theorem other_value :
    (otherTest t h u T M s v q b).eval y =
      let d := lookup H m h q b
      if 0 < d.val ∧ d.val / 2 < m ∧
        (if b then R.index h t + 1 = R.index h u else R.index h u + 1 = R.index h t) ∧
        certAt R E h (R.index h t) u d M then 1 else 0 := by
  dsimp only [otherTest]
  rw [Raw.lookup_eq,Test.eval_times,neighbor_value t h hx hr hh u _ b hk,hq]
  simp only [cert_eq t h u T M s v E ht hs hv, and_true]
  split_ifs <;> first | norm_num; done | exfalso; tauto

end IntervalSums.Signed.Gram.Literal

