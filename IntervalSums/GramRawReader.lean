/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPanel
public import IntervalSums.GramTestOps
public import IntervalSums.PacketSignedObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A joint reader for one physical source

The panel and transcript read the same source. Their product is
the raw joint column, including the two invalid column cases.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Row
open Classical Finset Comparison.Pivot.Band
noncomputable section

theorem states_full {a D d f U : ℕ} {c : Cell} (u : Row a D d f c (2^a) 0 U) :
    Fintype.card u.States ≤ 2 ^ (5*2^a + 2) := by
  have he : (perfect a).size+1 ≤ 2^a * 2^0 := by
    rw [perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos a),pow_zero,mul_one]
  rw [states_card]
  apply (Nat.mul_le_mul (ListCode.card_le u.sites.card he) (by decide : 3 ≤ 2^2)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hc := (card_le_univ ((perfect a).kept u.1.val))
  rw [Fintype.card_fin] at hc
  have heq := perfect_size a
  have := u.sites_bound
  omega

end
end IntervalSums.Anchor.Subdivision.Slice.Row

namespace IntervalSums.Signed.Gram.Raw
open Classical Finset Comparison Comparison.Pivot.Band Anchor.Subdivision
  Upper Upper.NamedKey.GridFit Flow Decorated Flow.TreeGram.Automaton

noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)
    {m M : ℕ} {d : Fin (IntervalSums.Full.cap m)} {H₀ : PhysicalHeader}

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)
local notation "a" => (m-d.val/2)
local notation "Stage" => Seed (U M d.val) (pos_U M d.val)

def readerBelow (t : Stage) (j : Origin.RawColumns d M H₀) : Test TreeLabel :=
  let p : Option (Slice.Marking a (D M d.val) H₀.d H₀.f) := j.1
  let q : Option (Slice.Row a (D M d.val) H₀.d H₀.f H₀.c (2^a) 0 (U M d.val)) := j.2
  match p, q with
  | some u, some v =>
      (test (u.readerBelow H₀.c T r h l o)).both (test (v.readerBelow t T r h l o))
  | _, _ => Test.fixed 0

theorem readerBelow_states (t : Stage) (j : Origin.RawColumns d M H₀) :
    (readerBelow (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      T r h l o t j).states ≤ 2 ^ (6*2^m + 12) := by
  rcases j with ⟨_|u,_|v⟩
  all_goals try exact Nat.one_le_two_pow
  rw [readerBelow, Test.states_both]
  refine (Nat.mul_le_mul (Slice.Marking.states_le u H₀.c) (Slice.Row.states_full v)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m (d.val/2))
  omega

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem readerBelow_joint (t : Stage) (j : Origin.RawColumns d M H₀)
    {i : ℕ} (hh : h+l ≤ H+1) (hk : l+a ≤ k)
    (hm : i / 2^l = R.index (h+l) r) (ho : i % 2^l = o) (hi : i ∈ R.occupied h)
    {z : ℕ → ℝ} {g : ℝ} (W : Witness z (D M d.val) a H₀.d H₀.f (perfect a).size g H₀.c)
    (hz : Monotone z) (hz' : z = coords (R.block h i) a T) :
    ((readerBelow T r h l o t j).eval x : ℝ) = W.jointEntry hz (2^a) 0 2 t j := by
  subst z
  rcases j with ⟨_|u,_|v⟩
  · rw [Witness.jointEntry, show Labels.Multi.Panel.truth 2 (W.rawAnswer hz) none = 0 from rfl,zero_mul]
    rw [readerBelow,Test.eval_fixed,Rat.cast_zero]
  · rw [Witness.jointEntry, show Labels.Multi.Panel.truth 2 (W.rawAnswer hz) none = 0 from rfl,zero_mul]
    rw [readerBelow,Test.eval_fixed,Rat.cast_zero]
  · rw [Witness.jointEntry,Indexed.compress,mul_zero]
    rw [readerBelow,Test.eval_fixed,Rat.cast_zero]
  · rw [readerBelow,Test.eval_both,Rat.cast_mul,Witness.jointEntry]
    exact congrArg₂ (· * ·) (Slice.Marking.readerBelow_value u H₀.c T r h l o hx hr hh hk hm ho hi W hz)
      (Slice.Row.readerBelow_value v t T r h l o hx hr hh hk hm ho hi W hz)

variable {Ω : Type} (B : Origin M Ω d) (ω : Ω) (j : Origin.RawColumns d M B.H)

theorem readerBelow_value
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)
    {i : ℕ} (hh : h+l ≤ H+1) (hk : l+a ≤ k)
    (hm : i / 2^l = R.index (h+l) r) (ho : i % 2^l = o) (hi : i ∈ R.occupied h)
    (hz : B.z ω = coords (R.block h i) a T) :
    ((readerBelow T r h l o B.seed j).eval x : ℝ) = B.rawRecord ω j :=
  readerBelow_joint T r h l o hx hr B.seed j hh hk hm ho hi (B.W ω) (B.hz ω) hz

theorem readerAt_value
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)
    (hh : h ≤ H+1) (hk : a ≤ k) (hz : B.z ω = coords (R.block h (R.index h r)) a T) :
    ((readerBelow T r h 0 0 B.seed j).eval x : ℝ) = B.rawRecord ω j :=
  readerBelow_value T r h 0 0 B ω j hx hr hh (by simpa using hk) (by simp)
    (by simp [Nat.mod_one]) (R.index_mem h r) hz

end
end IntervalSums.Signed.Gram.Raw
