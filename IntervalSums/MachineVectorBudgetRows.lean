/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorBudgetTime
public import IntervalSums.MachineDyadicSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Actual row counts and a common time bound for all exponents

Only the ceiling of a finite exponent is needed. The machine may
receive that ceiling in binary. The maximum norm always selects the
uniform formulation. Count one nonnegativity inequality for each
expanded edge at each layer and allow one extra price inequality.
-/

namespace IntervalSums.Machine.VectorBudget
open CutSize CutLocal Lower Mixed Words SumProgram Multitape Dyadic

noncomputable def widthAt (m d u : Nat) (p : Exponent) (ε : Rat) :=
  match p with
  | .one => width m d u 1 ε
  | .finite x _ => width m d u ⌈x⌉₊ ε
  | .infty => uniformWidth u ε

theorem atDigits {N m d u : Nat} {ε : Rat} (p : Exponent)
    (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) :
    Digits N (widthAt m d u p ε) (1/(ε:ℝ)) (factor N d p (1/(ε:ℝ))) := by
  cases p with
  | one => exact selected_digits hN hu hm hd (show 1 ≤ 1 by decide) he h1
  | finite x hx =>
    exact selected_digits hN hu hm hd (Nat.ceil_pos.mpr (zero_lt_one.trans hx)) he h1
  | infty => exact uniform_digits hN hu he h1

section
variable {V G Y C I D A : Type} {n : ℕ} [Fintype G] [Fintype C] [Fintype I]
    [Nonempty C] [DecidableEq C] (z : Signed V G Y C I D A n)

theorem atRows {N : Nat} (p : Exponent)
    (hN : 2 ≤ N) (hu : z.u ≤ N) (hm : Fintype.card I ≤ N)
    (hn : n+1 ≤ N) (hG : Fintype.card G ≤ N) :
    let d := Fintype.card C
    let B := widthAt (Fintype.card I) d z.u p z.ε
    let Q := 1/(z.ε:ℝ)
    (Fintype.card (Fin (n+1) × Edge G C z.u B):ℝ) + 1 ≤ bound N d Q (factor N d p Q) := by
  have hd : 1 ≤ Fintype.card C := Fintype.card_pos
  have hQ : 1 ≤ 1/(z.ε:ℝ) :=
    (one_le_div (by exact_mod_cast z.positive)).mpr (by exact_mod_cast z.atMostOne)
  exact CutSize.rows G C hN hu hn hG hQ (factor_one hN hd hQ p)
    (atDigits p hN hu hm hd z.positive z.atMostOne)

theorem canonicalRows [Fintype V] [Fintype D] (p : Exponent) :
    let N := CutSize.inputSize z.X z.P + 2
    let d := Fintype.card C
    let B := widthAt (Fintype.card I) d z.canonical.u p z.ε
    let Q := 1/(z.ε:ℝ)
    (Fintype.card (Fin (n+1) × Edge G C z.canonical.u B):ℝ) + 1 ≤
      bound N d Q (factor N d p Q) := by
  have := z.canonical_bound
  apply atRows z.canonical (N := CutSize.inputSize z.X z.P + 2) p
  all_goals unfold CutSize.inputSize; omega

end


theorem atTapes {ι : Type} {x y : ι → Tape} {u m d B : ι → Nat}
    {ε : ι → Rat} {p : ι → Exponent} (hd : ∀ i, 1 ≤ d i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hB : ∀ i, B i = widthAt (m i) (d i) (u i) (p i) (ε i))
    (h : PT (fun i => budget (x i) (u i) (m i) (d i) (B i)) x y) :
    ∃ (q : Prog) (k : Nat), ∀ i,
      let tm := compile q.machine
      let src := setup (q.start, streams (x i) [])
      let N := solverSize (x i) (u i) (m i) (d i)
      let Q := 1/(ε i:ℝ)
      let T := (N:ℝ) ^ (k * (d i * Q * factor N (d i) (p i) Q))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  let N := fun i => solverSize (x i) (u i) (m i) (d i)
  have hn (i) : 2 ≤ N i := by unfold N solverSize structuralSize; omega
  have hu (i) : u i ≤ N i := by unfold N solverSize structuralSize; omega
  have hm (i) : m i ≤ N i := by unfold N solverSize structuralSize; omega
  have hQ (i) : 1 ≤ 1/(ε i:ℝ) :=
    (one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)
  refine tapes (t := fun i => factor (N i) (d i) (p i) (1/(ε i:ℝ)))
    hd he h1 (fun i => factor_one (hn i) (hd i) (hQ i) (p i)) ?_ h
  intro i
  rw [hB i]
  exact atDigits (p i) (hn i) (hu i) (hm i) (hd i) (he i) (h1 i)

end IntervalSums.Machine.VectorBudget
