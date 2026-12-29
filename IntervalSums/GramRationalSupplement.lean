/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalDirect
public import IntervalSums.GramRationalSmall
public import IntervalSums.UniformDirect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling compressed single and paired site records
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {D k H : ℕ}

@[macro_inline] private def smallAt (r : Fin (n+1)) (h : ℕ) (T : ℕ → ℚ) (d : Fin (Full.cap m))
    (i j p q : ℕ) {d₀ : Fin (Full.cap m)} {H₀ : PhysicalHeader}
    (hd : d = d₀) (hh : Raw.computedHeader T i j p q d M = H₀) (seed : PhysicalSeeds m M)
    (e : Origin.SmallRaw n d₀ M H₀) : Test (Decor P X δ H D (TurnRead.rules k)) :=
  Raw.smallBelow T r h 0 0 d M i j p q hh (seed d)
    (hd.symm ▸ e : Origin.SmallRaw n d M H₀)

private theorem smallAt_eq (r : Fin (n+1)) (h : ℕ) (T : ℕ → ℚ) (d : Fin (Full.cap m))
    (i j p q : ℕ) {d₀ : Fin (Full.cap m)} {H₀ : PhysicalHeader}
    (hd : d = d₀) (hh : Raw.computedHeader T i j p q d M = H₀) (seed : PhysicalSeeds m M)
    (e : Origin.SmallRaw n d₀ M H₀) {F : ℕ → ℝ} (hT : ∀ i, (T i:ℝ) = F i) :
    smallAt (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k)
      r h T d i j p q hd hh seed e = Raw.readerBelow F r h 0 0 (seed d₀) (Origin.restoreRaw F e) := by
  subst d₀
  exact Raw.smallBelow_eq T r h 0 0 d M i j p q hh (seed d) e hT

variable [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)
    (z : Z) (seed : PhysicalSeeds m M) (τ : Tag n m)
    (e : SmallPair M P V μ hμ weighted z τ)
    {w : Z → ℝ} (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℚ)
    (ht : ∀ i, (T i : ℝ) = (heights P V μ hμ weighted).T
      (RankData.level P (Scale.levels P V) z) i)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)

include ht in
def smallDirect : Test Tuple :=
  (indicator F z T M τ).both (pair fun b =>
    smallAt (cut F z (if b then 2 else 0)) (F.level z) T (Raw.distance V.H m (F.level z) τ.2.1 τ.1 b)
      (τ.2.2.2.2.1 b).1.val ((τ.2.2.2.2.1 b).2.val+1)
      τ.2.2.2.2.2.1.val (τ.2.2.2.2.2.2.val+1)
      (computed_distance P V z τ b F)
      (computed_header P V μ hμ weighted z τ b F T ht M) seed (e b))

include ht in
theorem smallDirect_eq :
    smallDirect (X := X) (δ := δ) (D := D) (k := k)
      P V μ hμ weighted z seed τ e F T ht = direct P V μ hμ weighted z seed τ
        (restorePair P V μ hμ weighted z τ e) F T := by
  unfold smallDirect direct restorePair
  apply congrArg ((indicator F z T M τ : Test Tuple).both)
  apply congrArg pair
  funext b
  rw [smallAt_eq _ _ _ _ _ _ _ _ _ _ _ _ ht,cut_eq,F.level_eq]
  cases b <;> rfl

end IntervalSums.Signed.Gram.Literal

namespace IntervalSums.Signed.Gram.Incidence
open Finset Flow Decorated Flow.TreeGram.Automaton
  TurnRead.Physical.Direct Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (m M : ℕ) (D : Heights n I H)
    (T : ℕ → ℕ → ℚ) (hT : ∀ h i, (T h i:ℝ) = D.T h i)

include hT in
@[macro_inline] def smallSite (e : SmallSites m M D) : Test (Decor P X δ H E (TurnRead.rules k)) :=
  let G := e.1
  (test (reader G id)).both
    (Raw.smallBelow (T G.h.val) G.lo G.h.val 0 0 G.d M
      G.lo.val (G.hi.val+1) G.left.val (G.right.val+1)
      (siteHeader_eq m M D T hT G) e.2.1 e.2.2)

include hT in
theorem smallSite_eq (e : SmallSites m M D) :
    smallSite (P := P) (X := X) (δ := δ) (E := E) (k := k)
      m M D T hT e = siteTest m M D (restoreSite D e) := by
  dsimp only [smallSite,siteTest,restoreSite]
  rw [Raw.smallBelow_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hT _)]

end IntervalSums.Signed.Gram.Incidence
