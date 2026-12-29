/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyDown
public import IntervalSums.GramReadyCheck
public import IntervalSums.GramInputReadersArmBase
public import IntervalSums.GramInputReadersSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The gate at any physical position of a legal derivation

Unlabelled tuples have no occurrences. For labelled tuples the role
determines which pair of intervals to test and the prefix of the tag.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Position
open Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.ExpandedPositions RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ)
    (b : Fin 16) (i : Source m) (q : ShortHeader.Query m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def role : Test Tuple :=
  match i.2 with
  | .inl t => Rising.read C u b i.1 t q.missing q.source q.target
  | .inr (.inl t) => PairRead.downTest C u b i.1 t q.missing q.source q.target
  | .inr (.inr (t,_)) => PairRead.gridTest C u b i.1 t q.missing q.source q.target

theorem role_value (r : Cuts.Realized n H m u C) {y : Flow.Tree Tuple}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = r.X.r i)
    (hu : u ≤ H+1) (hk : Full.cap m ≤ k) :
    (role C u b i q).eval y =
      if q.applyTo (Cuts.allBlocks r.cuts r.occ b i) then 1 else 0 := by
  rcases i with ⟨d,t|t|⟨t,l⟩⟩
  · exact Rising.read_value C u b d t _ _ _ r hx hr hu hk
  · exact PairRead.down_value C u b d t _ _ _ r hx hr
  exact PairRead.grid_value C u b d t _ _ _ r l hx hr

def corners (v : Tuple) : Cuts :=
  ⟨(Decorated.src v).1.lo.val,(Decorated.src v).1.hi.val+1,Decorated.pivotAt v⟩

def single (v : Tuple) (b : Fin 16) (i : Source m) (q : ShortHeader.Query m) : Test Tuple :=
  if (Decorated.src v).2.isSome then role (corners v) (Decorated.src v).1.level.val b i q
  else Test.fixed (if q.missing then 1 else 0)

section Legal
variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (mode : EndpointMode) (hn : 0 < n) (hk : Full.cap m ≤ k)

include hk in
theorem single_value (v : Choice P V k) (ω : Legal (base P V k)) (hv : 0 < ω.val.count v) :
    (single v b i q).eval ω.val =
      if q.applyTo ((legalPlacement P V μ hμ mode hn m v).block ω b i) then 1 else 0 := by
  change _ = if q.applyTo (Cuts.entries (legalNode P V m v) ω b i) then 1 else 0
  rw [single,Cuts.entries]
  split
  · next hb =>
    obtain ⟨r,hr,hX⟩ := legal_selected P V m v ω ⟨hv,Option.isSome_iff_ne_none.mp hb⟩
    rw [hr,Option.bind_some]
    exact role_value (cuts P V v) (level P V v) b i q r ω.property
      (fun j => by rw [hX]; rfl) (Nat.le_of_lt_succ (Decorated.src v).1.level.isLt) hk
  next hb =>
    have hh : ¬labelled P V v ω := fun h => hb (Option.isSome_iff_ne_none.mpr h.2)
    rw [legalNode,dif_neg hh,Option.bind_none,Test.eval_fixed]
    rfl

end Legal
end IntervalSums.TurnRead.Physical.Build.Closed.Position
