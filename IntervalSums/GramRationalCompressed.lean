/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCompressed
public import IntervalSums.GramRationalJoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a compressed pair column

The level and physical cuts are obtained from the input table.
Only the supplied tag determines which four site readers to request.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit
  TurnRead.Physical TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M : ℕ} {S A I Z Ω J : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (R : Ω → RankData n V.H)
    (z : Z) (seed : PhysicalSeeds m M) (τ : PairTag n V.H m) (b : Bool)
    (e : PairSlice M P V μ hμ z τ)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "E₀" => heights P V μ hμ false
local notation "u₀" => endpointCut P z
local notation "key₀" => pairKey m M P V μ hμ R z

variable {X : Fin n → A → ℕ} {δ : ℝ} {D k : ℕ} {w : Z → ℝ}
    (F : Enumerate.PriceData P (Scale.levels P V) w) (T : ℕ → ℕ → ℚ)
    (ht : ∀ h i, (T h i : ℝ) = (heights P V μ hμ false).T h i)

local notation "Tuple" => Decor P X δ V.H D (TurnRead.rules k)

def sitesAt (p : Bool → Option Bool) (a : Bool × Bool) : Site n V.H m :=
  let v := τ.1.2.2.2.2.2
  let h : Fin (V.H+1) := ⟨F.level z,by
    rw [F.level_eq]
    exact Nat.lt_succ_of_le ((Scale.levels P V).height_le _)⟩
  let base : Site n V.H m :=
    ⟨h,none,PatternRoles.singleton m,v.1,v.2,v.1,v.2⟩
  let s := if a.1 then τ.1.1 else p
  ((s a.2).bind (τ.2.1 a.2)).getD base

theorem sitesAt_eq (p : Bool → Option Bool) :
    sitesAt P V z τ F p = pairSites P V z τ p := by
  funext a
  simp only [sitesAt,F.level_eq]
  rfl

include ht in
def rationalCompressed : Test Tuple :=
  (pairReader (cut F z 1) (F.level z) (fun b => cut F z (if b then 2 else 0))
    (T (F.level z)) M τ).both
      (rationalJoint E₀ seed (sitesAt P V z τ F e.1)
        ((sitesAt_eq P V z τ F e.1).symm ▸ e.2) T ht)

include ht in
theorem rationalCompressed_eq :
    (rationalCompressed P V μ hμ z seed τ e F T ht : Test Tuple) =
      compressed P V μ hμ z seed τ e (T (F.level z)) := by
  have he : (fun b : Bool => cut F z (if b then 2 else 0)) = u₀ := by
    funext b
    cases b <;> rw [cut_eq] <;> rfl
  rw [rationalCompressed,he,cut_eq,compressed,rationalJoint_eq]
  have hc (G G' : Bool × Bool → Site n V.H m) (h : G = G') (j : Slice M E₀ G') :
      (joint E₀ seed G (h.symm ▸ j) : Test Tuple) = joint E₀ seed G' j := by
    subst G
    rfl
  rw [hc _ _ (sitesAt_eq P V z τ F e.1),F.level_eq]
  rfl

end IntervalSums.Signed.Gram.Literal

