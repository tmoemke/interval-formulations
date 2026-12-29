/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGrant
public import IntervalSums.GramCompile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The concrete anchor and address slack columns

These tests are on individual legal derivations. The positivity test
uses the exact-shift mixture and matches the original projected slack
without an enumeration of shifts in the column index.
-/
namespace IntervalSums.Signed.Gram.Incidence

open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  TurnRead.Physical TurnRead.Physical.Direct Upper.NamedKey Upper.NamedKey.ExpandedPositions RankData

variable {n H D k m : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    [DecidableEq (Site n H m)] (turn : B → Fin (2^k))
    (active : I × Bool → Site n H m → Bool) (cut : Z → Fin (n+1)) (h : Z → ℕ)

def slack : (I × Bool) ⊕ Z → Test (Decor P X δ H D W)
  | .inl j => test (anchor turn (active j))
  | .inr z => test (penaltySlack turn (cut z) (h z) (Full.cap m) (2^m))

section Physical
variable [Fintype I] {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Site n V.H m)] (L : Heights n I V.H) (M : ℕ)
    (a : I × Bool → Site n V.H m → Bool)
    (ha : ∀ j G, a j G ↔ (G.policy L M (fun _ => 1)).α j ≠ 0)
    (hk : Full.cap m ≤ k)

local notation "T" => TurnRead.Choice P V k
local notation "sl" => slack (P := P) id a (fun z => Address.cut (P.addr z)) (RankData.level P (Scale.levels P V))

noncomputable def feeRow (P : Instance n A S I Z) (V : Scale.Reduction n (Scale.scales P) ε)
    (L : Heights n I V.H) (M m : ℕ) (R : RankData n V.H) : (I × Bool) ⊕ Z → ℝ
  | .inl j => 18 / (2:ℝ)^m - granted R L M j m
  | .inr z => 18 / (2:ℝ)^m - fee P V R z m / 18

include ha hk

theorem slack_value {x : Flow.Tree T} (hx : (TurnRead.base P V k).Accepted x)
    {R : RankData n V.H} (hr : ∀ i, TurnRead.rank x i = R.r i) (j : (I × Bool) ⊕ Z) :
    (((sl j).read.value x) : ℝ) = feeRow P V L M m R j := by
  cases j with
  | inl j => exact anchor_value id hx hr (TurnRead.carries k) hk L M j _ (ha j)
  | inr z =>
    let t := (P.addr z).cut
    let h := RankData.level P (Scale.levels P V) z
    have hh : h ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
    change ((penaltySlack id t h (Full.cap m) (2^m)).value x : ℝ) = _
    rw [penaltySlack_value id t h (TurnRead.carries k) hk hh hx,hr]
    push_cast
    rfl


theorem truthful_slack (hε : 0 < ε) (hε' : ε ≤ 1) (ω : AcceptedWord P) (j : (I × Bool) ⊕ Z) :
    (∑ i, ShiftRows.weights V.H ω i *
      ((sl j).read.value (TurnRead.pick P V k hε hε' (ω,i)) : ℝ)) =
      TurnRead.Physical.Direct.shiftSlack m M P V L ω j := by
  have he (i : Fin (2^V.H)) :
      ((sl j).read.value (TurnRead.pick P V k hε hε' (ω,i)) : ℝ) =
        feeRow P V L M m (TurnRead.Physical.shifted P V (ω,i)) j := by
    have hu := (TurnRead.exact P V k hε hε' ω.property i).choose_spec
    exact slack_value L M a ha hk hu.1 hu.2.2 j
  simp only [he]
  cases j <;>
    simp only [TurnRead.Physical.Direct.shiftSlack,feeRow,average,mul_sub,sum_sub_distrib,
      ← sum_mul,ShiftRows.normal,one_mul]

end Physical
end IntervalSums.Signed.Gram.Incidence
