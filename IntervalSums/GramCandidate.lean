/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramFeeReader
public import IntervalSums.GramReaderSigns
public import IntervalSums.UniformSelectSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a proposed source site or its absence

Summing the positive tests gives either zero or one, because at most
one site satisfies the candidate specification.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow.TreeGram Flow.TreeGram.Automaton TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (b c : Bool) (G : Site n H m) (g : Option (Site n H m))

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def matchesSite : Test Tuple :=
  (test (Incidence.reader G id)).times
    (if 0 < m ∧ G.h.val = h ∧ G.dir = (if c then some b else none) ∧
        G.left.val ≤ t.val ∧ t.val ≤ G.right.val then 1 else 0)

def candidate : Test Tuple :=
  match g with
  | some s => matchesSite t h b c s
  | none => (Test.total (matchesSite (H:=H) (m:=m) t h b c)).minus

theorem site_signs : Signs (matchesSite t h b c G : Test Tuple) :=
  Signs.times (Signs.ofBits (Incidence.reader_bits G id)) (Bit.indicator _)

theorem candidate_signs : Signs (candidate t h b c g : Test Tuple) := by
  cases g
  · apply Signs.minus
    unfold Signs Test.total test
    dsimp only
    apply Weights.join_all
    intro i
    exact site_signs ..
  exact site_signs ..

theorem candidate_states : (candidate t h b c g : Test Tuple).states ≤
    1 + Fintype.card (Site n H m) * 8 := by
  have hc : ∀ s : Site n H m, (matchesSite t h b c s : Test Tuple).states = 8 := by
    intro s
    change Fintype.card (Bool × Bool × Bool) = _
    simp
  cases g with
  | some s =>
    rw [candidate,hc]
    have hi := Fintype.card_pos_iff.mpr (Nonempty.intro s)
    omega
  | none =>
    rw [candidate,Test.states_minus]
    exact Nat.add_le_add_left (Test.states_total_le _ fun i => (hc i).le) _

variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (R : RankData n V.H) (z : Z)
    {y : Flow.Tree (Decor P X δ V.H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ V.H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i) (hk : Full.cap m ≤ k)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "t₀" => Address.cut (P.addr z)

include hx hr hk

theorem matches_value (s : Site n V.H m) :
    (matchesSite t₀ h₀ b c s).eval y =
      if candidateSite P V R m z b c = some s then 1 else 0 := by
  classical
  apply Rat.cast_injective (α := ℝ)
  rw [matchesSite,Test.eval_times,Rat.cast_mul]
  have he := Incidence.reader_value s id hx hr (TurnRead.carries k) hk
  unfold Test.eval test
  dsimp only
  rw [he,Site.flag]
  simp only [candidate_iff,Site.Candidate,Fin.ext_iff,levelFin,candidateDir,
    apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_zero,Rat.cast_one]
  split_ifs <;> first | norm_num; done | exfalso; tauto

theorem candidate_value (s : Option (Site n V.H m)) :
    (candidate t₀ h₀ b c s).eval y =
      if candidateSite P V R m z b c = s then 1 else 0 := by
  cases s with
  | some s => exact matches_value b c P V R z hx hr hk s
  | none =>
    simp only [candidate, Test.eval_minus,Test.eval_total,matches_value b c P V R z hx hr hk]
    cases candidateSite P V R m z b c <;> simp

end IntervalSums.Signed.Gram.Literal

