/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSite
public import IntervalSums.GramMany
public import IntervalSums.PacketSignedBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing local incidence costs before averaging shifts

The choice of active sites for an anchor is a static table indexed
by the two endpoint pairs. The reader needs no address weight or
shift as input. Its expected slack over exact shifts is precisely
the nonnegative anchor column of the signed formulation.
-/
namespace IntervalSums.Signed.Gram.Incidence

open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  TurnRead.Physical TurnRead.Physical.Direct Upper.NamedKey Upper.NamedKey.ExpandedPositions RankData

variable {n H D k m : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    [DecidableEq (Site n H m)] (turn : B → Fin (2^k))

abbrev Many (n H m : ℕ) := Σ _ : Site n H m, Bool × Bool × Bool

def total (price : Site n H m → ℚ) : Automaton (Decor P X δ H D W) (Many n H m) :=
  sumOf (fun G => (reader G turn).scale (price G))

def anchor (active : Site n H m → Bool) : Automaton (Decor P X δ H D W) (Unit ⊕ Many n H m) :=
  (constant (18 / 2^m)).plus
    (total turn (fun G => if active G then -(1/2^(m - G.d.val/2)) else 0))


variable {x : Flow.Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x)
    {R : RankData n H} (hr : ∀ i, TurnRead.rank x i = R.r i)
    (hw : TurnRead.Carries W turn) (hk : Full.cap m ≤ k)

include hx hr hw hk

theorem total_value (price : Site n H m → ℚ) :
    ((total turn price).value x : ℝ) = ∑ G, (price G : ℝ) * G.flag R := by
  rw [total,sumOf_value,Rat.cast_sum]
  exact sum_congr rfl fun G _ => by rw [scale_value,Rat.cast_mul,reader_value G turn hx hr hw hk]

theorem anchor_value [Fintype I] (L : Heights n I H) (M : ℕ) (j : I × Bool)
    (active : Site n H m → Bool)
    (ha : ∀ G, active G ↔ (G.policy L M (fun _ => 1)).α j ≠ 0) :
    ((anchor turn active).value x : ℝ) = 18 / (2:ℝ)^m - granted R L M j m := by
  classical
  rw [anchor,plus_value,Rat.cast_add,constant_value,total_value turn hx hr hw hk,
    granted,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · norm_num
  refine sum_congr rfl fun G _ => ?_
  unfold Site.unitCost Site.grant Site.flag
  by_cases hg : G.Realized R <;> by_cases he : (G.policy L M (fun _ => 1)).α j ≠ 0 <;>
    simp [ha,hg,he]

end IntervalSums.Signed.Gram.Incidence
