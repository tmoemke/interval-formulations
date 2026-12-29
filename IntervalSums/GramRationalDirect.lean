/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalReader
public import IntervalSums.GramDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling both address records from a rational price table

The actual orientation and distance are recomputed from the tag.
Each seed is accessed at that computed distance. The logical
description of a record is used only to type the input.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {D k H : ℕ}

@[macro_inline] private def rawAt (r : Fin (n+1)) (h : ℕ) (T : ℕ → ℚ) (d : Fin (Full.cap m))
    (i j p q : ℕ) {d₀ : Fin (Full.cap m)} {H₀ : PhysicalHeader}
    (hd : d = d₀) (hh : Raw.computedHeader T i j p q d M = H₀) (seed : PhysicalSeeds m M)
    (e : Origin.RawColumns d₀ M H₀) : Test (Decor P X δ H D (TurnRead.rules k)) :=
  Raw.rationalBelow T r h 0 0 d M i j p q hh (seed d)
    (hd.symm ▸ e : Origin.RawColumns d M H₀)

private theorem rawAt_eq (r : Fin (n+1)) (h : ℕ) (T : ℕ → ℚ) (d : Fin (Full.cap m))
    (i j p q : ℕ) {d₀ : Fin (Full.cap m)} {H₀ : PhysicalHeader}
    (hd : d = d₀) (hh : Raw.computedHeader T i j p q d M = H₀) (seed : PhysicalSeeds m M)
    (e : Origin.RawColumns d₀ M H₀) {F : ℕ → ℝ} (hT : ∀ i, (T i:ℝ) = F i) :
    rawAt (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k)
      r h T d i j p q hd hh seed e = Raw.readerBelow F r h 0 0 (seed d₀) e := by
  subst d₀
  exact Raw.rationalBelow_eq T r h 0 0 d M i j p q hh (seed d) e hT

variable [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    (z : Z) (seed : PhysicalSeeds m M) (τ : Tag n m) (b : Bool)
    (e : PairRows M P V μ hμ weighted z τ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℚ)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)

theorem computed_distance :
    Raw.distance V.H m (F.level z) τ.2.1 τ.1 b = offset P V z b τ := by
  rw [F.level_eq]
  exact Raw.distance_eq P V z m τ.2.1 τ.1 b

include ht in
theorem computed_header (M : ℕ) :
    Raw.computedHeader T (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1) (Raw.distance V.H m (F.level z) τ.2.1 τ.1 b) M =
        header M P V μ hμ weighted z b τ := by
  rw [computed_distance P V z τ b F]
  exact Raw.computedHeader_eq T (offset P V z b τ) M _ _ _ _ ht

include ht in
def rationalDirect : Test Tuple :=
  (indicator F z T M τ).both (pair fun b =>
    rawAt (cut F z (if b then 2 else 0)) (F.level z) T (Raw.distance V.H m (F.level z) τ.2.1 τ.1 b)
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V z τ b F)
      (computed_header P V μ hμ weighted z τ b F T ht M) seed (e b))

include ht in
theorem rationalDirect_eq :
    rationalDirect (X := X) (δ := δ) (D := D) (k := k)
      P V μ hμ weighted z seed τ e F T ht = direct P V μ hμ weighted z seed τ e F T := by
  unfold rationalDirect direct
  apply congrArg ((indicator F z T M τ : Test Tuple).both)
  apply congrArg pair
  funext b
  rw [rawAt_eq _ _ _ _ _ _ _ _ _ _ _ _ ht,cut_eq,F.level_eq]
  cases b <;> rfl

end IntervalSums.Signed.Gram.Literal
