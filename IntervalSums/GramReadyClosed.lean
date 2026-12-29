/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyGates
public import IntervalSums.GramReadyBits
public import IntervalSums.GramReadyCoded
public import IntervalSums.GramReadyAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical gates on all legal derivations

The tuple and an indexed request determine a rational test. Its
semantics are proved for every derivation of the grammar, using
the same rank vector for all positions. The compressed gate never
enumerates endpoint codes.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Flow.TreeGram Flow.TreeGram.Automaton Signed Signed.Gram Upper Upper.NamedKey
  Upper.NamedKey.ExpandedPositions Upper.Uniform RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {n H D k m M : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℕ → ℚ)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

namespace Position
def piece (v : Tuple) (j : Location m 16) (q : MakeQuery m) : Piece Tuple where
  read := atAddress T v j q
  bits := by
    unfold atAddress
    split
    · exact Bits.constant (Bit.indicator _)
    exact single_bits _ _ _ _
  states := by
    unfold atAddress
    split
    · rw [Test.states_fixed]
      decide
    exact single_states _ _ _ _

def ordinary : Full n m M Tuple :=
  fun v j z => piece T v j (fun f a => ShortHeader.Query.exactCode f a z)

def compressed (M : ℕ) : Coded n m Tuple :=
  fun v j z s e => piece T v j (fun f a => ShortHeader.Query.compressed M f a s e z)

end Position

variable [Fintype I] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : Bool) (hn : 0 < n) (m M : ℕ)

local notation "Ω" => Legal (base P V k)
local notation "place" => legalPlacement P V μ hμ false hn m
local notation "keyAt" => fun v : Choice P V k => ((place) v).choose M
local notation "refAt" => fun v : Choice P V k => fun b i =>
  ((place) v).coord b i (((place) v).ref b i)

open Classical in
theorem fullGate_value (T : ℕ → ℕ → ℚ)
    (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ weighted).T h j) (hk : Full.cap m ≤ k)
    (v : Choice P V k) (w : FullKey n m M 16) (ω : Ω) (hv : 0 < ω.val.count v) :
    ((Position.localGate (Position.ordinary T) v w).eval ω.val : ℝ) =
      if w = (legalPlacement P V μ hμ weighted hn m v).choose M ω then 1 else 0 := by
  apply Position.localGate_value
  intro j
  exact Position.ordinary_value T P V μ hμ weighted hn ht hk v ω hv j _

open Classical in
theorem compressedGate_value (T : ℕ → ℕ → ℚ)
    (ht : ∀ h j, (T h j : ℝ) = (heights P V μ hμ false).T h j) (hk : Full.cap m ≤ k)
    (v : Choice P V k) (w : Skeleton n m 16) (s : ShortHeader.SeedAt n m)
    (e : Location m 16 × Bool → Script (Uniform.scale n m) (Uniform.scale n m))
    (ω : Ω) (hv : 0 < ω.val.count v) :
    ((Position.codedGate (Position.compressed T M) v w s e).eval ω.val : ℝ) =
      if skeleton ((keyAt) v ω) = w ∧
        ∀ j, Script.accepts s (e j) (points ((refAt) v) ((keyAt) v ω) j) then 1 else 0 := by
  apply Position.codedGate_value
  intro j
  let z := w j
  let r := fun b => e (j,b)
  let y := (keyAt) v ω
  let ref := (refAt) v
  let q := fun f a => ShortHeader.Query.compressed M f a s r z
  let goal (x : Location m 16) :=
    skeleton y x = z ∧ ∀ b, Script.accepts s (r b) (points ref y (x,b))
  refine Position.address_value T P V μ hμ false hn hk v ω hv j q goal ?_ ?_
  · intro hj
    have hu : y j.1 j.2 = none := ((place) v).unused ω hj
    have hp := ShortHeader.accepted_points s r ref y j 0
      (by rw [hj,Rat.cast_zero]; rfl) (fun _ => hu)
    unfold goal skeleton
    rw [← hp,hu]
    exact ShortHeader.Query.compressed_missing ..
  intro b i
  let x : Location m 16 := (position b i,i.1)
  let f := T (Cuts.levelAt (level P V v) i)
  have hp := ShortHeader.accepted_points s r ref y x (f (((place) v).ref b i))
    (by dsimp only [x]; rw [address_position]; exact ht _ _)
    (fun h => ((place) v).unused ω h)
  change _ ↔ goal x
  unfold goal skeleton
  rw [← hp]
  exact ShortHeader.Query.compressed_iff ((place) v) b i ω f (ht _) rfl M s r z

end IntervalSums.TurnRead.Physical.Build.Closed
