/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadySingle

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Mapping a padded position to its physical role

All coordinates used by the executable test are rational. Surplus
positions have zero reference and use the absent outcome directly.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Position
open Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.ExpandedPositions RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000

variable {n H D k m M : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℕ → ℚ)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)
local notation "Index" => Fin (ExpandedPositions.width 16 m) × Fin (Full.cap m)

abbrev MakeQuery (m : ℕ) := (ℕ → ℚ) → ℚ → ShortHeader.Query m

def atAddress (v : Tuple) (j : Index) (q : MakeQuery m) : Test Tuple :=
  match address (e := 16) j.1 j.2 with
  | none => Test.fixed (if (q (fun _ => 0) 0).missing then 1 else 0)
  | some (b,i) =>
    let f := T (Cuts.levelAt (Decorated.src v).1.level.val i)
    single v b i (q f (f ((corners v).ref Cuts.colors b i)))

variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (w : Bool) (hn : 0 < n) (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ w).T h j)
    (hk : Full.cap m ≤ k) (v : Choice P V k) (ω : Legal (base P V k)) (hv : 0 < ω.val.count v)

local notation "place" => legalPlacement P V μ hμ w hn m v
local notation "coord" => fun i : Source m => T (Cuts.levelAt (level P V v) i)

include hk hv in
open Classical in
theorem address_value (j : Index) (q : MakeQuery m) (p : Index → Prop) [DecidablePred p]
    (hempty : address (e := 16) j.1 j.2 = none → ((q (fun _ => 0) 0).missing ↔ p j))
    (hused : ∀ b i,
      (q ((coord) i) ((coord) i ((place).ref b i))).applyTo ((place).block ω b i) ↔
        p (position b i,i.1)) :
    ((atAddress T v j q).eval ω.val : ℝ) = if p j then 1 else 0 := by
  cases h : address (e := 16) j.1 j.2 with
  | none =>
    rw [atAddress,h,Test.eval_fixed]
    simp only [apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_zero,Rat.cast_one]
    exact if_congr (hempty h) rfl rfl
  | some a =>
    rcases a with ⟨b,i⟩
    rw [atAddress,h]
    dsimp only
    rw [single_value _ _ _ P V μ hμ w hn hk v ω hv]
    simp only [apply_ite (fun x : ℚ => (x : ℝ)),Rat.cast_zero,Rat.cast_one]
    refine if_congr ?_ rfl rfl
    rw [show j = _ from (address_inverse h)]
    exact hused b i

include ht hk hv in
theorem ordinary_value (j : Index) (z : Option (ShortHeader.Code n m M)) :
    ((atAddress T v j (fun f a => ShortHeader.Query.exactCode f a z)).eval ω.val : ℝ) =
      if z = (place).choose M ω j.1 j.2 then 1 else 0 := by
  refine address_value T P V μ hμ w hn hk v ω hv j (fun f a => ShortHeader.Query.exactCode f a z)
    (fun j => z = (place).choose M ω j.1 j.2) ?_ ?_
  · intro h
    rw [(place).unused ω h]
    exact ShortHeader.Query.exactCode_missing ..
  intro b i
  exact ShortHeader.Query.exactCode_iff (place) b i ω _ (ht _) rfl z

end IntervalSums.TurnRead.Physical.Build.Closed.Position
