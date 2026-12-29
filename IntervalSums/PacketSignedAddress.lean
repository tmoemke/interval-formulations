/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedCount
public import IntervalSums.PacketRankValue
public import IntervalSums.PacketRawBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Single-address proxy comparison on arbitrary ranks

The active distance can be read from the target turns. Each source's
disagreement charge is exactly a function of its raw and proxy pivot
counts, so these two counts suffice for the signed comparison.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (α : I → ℝ)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b

def charge : ℝ :=
  match sel b with
  | none => 0
  | some c =>
    let d := if c then PatternRoles.lookup V.H m h₀ (Turns.memory _ j₀) b
      else PatternRoles.singleton m
    let x : PairSample m M := ⟨R.block h₀ (R.index h₀ endpt),R.block h₀ j₀,seed⟩
    2 / (2:ℝ)^(m-d.val/2) * x.disagreements D₀ h₀ d (if c then some b else none) α (endpt).val

theorem charge_nonneg : 0 ≤ charge P V μ hμ weighted α R seed z b := by
  unfold charge
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (PairSample.disagreements_nonneg ..)

def distance (m : ℕ) (u : Fin (2^Full.cap m)) (s : Bool → Option Bool) (a : Bool) :=
  if s a = some true then PatternRoles.lookup V.H m h₀ u a else PatternRoles.singleton m

def route (s : Bool → Option Bool) (a : Bool) := if s a = some true then some a else none

def bands (m : ℕ) (u : Fin (2^Full.cap m)) (s : Bool → Option Bool) :=
  min (m - (distance P V z m u s false).val/2) (m - (distance P V z m u s true).val/2)

def fee (m : ℕ) := Shift.penalty V.H h₀ (Full.cap m) (R.center P z) (2^m)

theorem fee_nonneg (m : ℕ) : 0 ≤ fee P V R z m :=
  Shift.penalty_nonneg _ _ _ _ (by positivity)

theorem fee_read (m : ℕ) : fee P V R z m =
    Turns.fee V.H h₀ (Full.cap m) (Turns.memory _ j₀) (2^m) :=
  (Turns.fee_eq _ _ _ _ _).symm

theorem distance_le_fee (s : Bool → Option Bool) :
    36 / (2:ℝ)^(m-(distance P V z m (Turns.memory _ j₀) s b).val/2) ≤
      fee P V R z m := by
  let t := (distance P V z m (Turns.memory _ j₀) s b).val/2
  rw [fee_read]
  refine le_trans (b := 36 * (2:ℝ)^t / 2^m) ?_ (Shift.le_penalty (by positivity) ?_)

  · change 36 / (2:ℝ)^(m-t) ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
  unfold distance
  split
  · exact (lookup_sound ..).imp_right fun h => ⟨b,h⟩
  exact Or.inl rfl

theorem bands_le_fee (s : Bool → Option Bool) :
    2 / (2:ℝ)^(bands P V z m (Turns.memory _ j₀) s) ≤ fee P V R z m / 18 := by
  let f (a : Bool) := m - (distance P V z m (Turns.memory _ j₀) s a).val/2
  change 2 / (2:ℝ)^(min (f false) (f true)) ≤ _
  rcases min_choice (f false) (f true) with h|h
  · rw [h]
    have he : 36 / (2:ℝ)^(f false) ≤ fee P V R z m := distance_le_fee P V R z false s
    rw [div_eq_mul_inv] at he ⊢
    linarith
  rw [h]
  have he : 36 / (2:ℝ)^(f true) ≤ fee P V R z m := distance_le_fee P V R z true s
  rw [div_eq_mul_inv] at he ⊢
  linarith

end
end IntervalSums.TurnRead.Physical.Direct
