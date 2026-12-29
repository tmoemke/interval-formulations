/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSlack
public import IntervalSums.PacketSignedObservation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The small address tag

Six physical cuts, recent turns and three integer counts suffice,
together with the two source choices. In particular no coordinate of
the objective occurs here. The tag also determines the shift penalty.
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

local notation "A₀" => R.block h₀ (R.index h₀ endpt)
local notation "B₀" => R.block h₀ j₀
local notation "turn" => Turns.memory (Full.cap m) j₀
local notation "d₀" => distance P V z m turn sel b
local notation "l₀" => bands P V z m turn sel
local notation "u₀" => Fin.val (endpointCut P z b)

local notation "rawNum" => inputCount m M P V μ hμ weighted R z
local notation "outNum" => outputCount P V μ hμ weighted α R seed z
local notation "label" => bucketAt m M P V μ hμ weighted R z
local notation "rawVal" => rawPayoff P V μ hμ weighted m M R z sel
local notation "proxyVal" => rankValue P V μ hμ weighted α R seed z
local notation "cost" => charge P V μ hμ weighted α R seed z

abbrev Span (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Tag (n m : ℕ) := (Bool → Option Bool) × Fin (2^Full.cap m) × Fin (2^m) ×
  (Bool → Fin (2^m)) × (Bool → Span n) × Span n

def ends {H : ℕ} (X : RankData n H) (h i : ℕ) : Span n :=
  (⟨(X.block h i).lo,Nat.lt_succ_of_le ((X.block h i).nonempty.trans (X.block_hi h i))⟩,
   ⟨(X.block h i).hi,Nat.lt_succ_of_le (X.block_hi h i)⟩)

variable (m M) in
def tag : Tag n m :=
  (sel, turn, ⟨label,bucketAt_lt P V μ hμ weighted R z⟩,
    (fun a => ⟨rawNum a,inputCount_lt P V μ hμ weighted R z a⟩),
    (fun a => ends R h₀ (R.index h₀ (endpointCut P z a))),ends R h₀ j₀)

local notation "tagAt" => tag m M P V μ hμ weighted

variable (τ : Tag n m)

def offset := distance P V z m τ.2.1 τ.1 b

def span (T : ℕ → ℝ) (i : Span n) := T (i.2.val+1) - T i.1.val

def view (M : ℕ) :=
  let u := τ.2.2.2.2.1 b
  let v := τ.2.2.2.2.2
  let T := (D₀).T h₀
  ShortHeader.absolute M (offset P V z b τ,0,0) (T u.1.val) (T (u.2.val+1))
    (max (span T u) (span T v))

variable (M) in
def strategy :=
  let v := view P V μ hμ weighted z b τ M
  (D₀).policy h₀ α (route τ.1 b) (some (v.first,v.last))

variable (M) in
def header := (view P V μ hμ weighted z b τ M).physical M

theorem header_eq (he : tagAt R z = τ) :
    ((D₀).pairOrigin h₀ A₀ B₀ (offset P V z b τ) seed).H =
      header M P V μ hμ weighted z b τ := by
  subst τ
  rfl

theorem output_eq (he : tagAt R z = τ) :
    outNum b =
      pivotCount (((D₀).pairOrigin h₀ A₀ B₀ (offset P V z b τ) seed).vector
        (strategy M P V μ hμ weighted α z b τ) ()) ((D₀).T h₀ u₀) := by
  subst τ
  rfl

def bill (w : ℝ) (y : Bool → ℕ) :=
  let q := τ.2.1
  let s := τ.1
  let u := τ.2.2.1.val
  let x (b : Bool) := (τ.2.2.2.1 b).val
  let e := Turns.fee V.H h₀ (Full.cap m) q (2^m) / 18 + ∑ b,
    countCharge m (offset P V z b τ) (s b) (x b) (y b)
  |w| * e - w * (evaluate P V z m q s u x - evaluate P V z m q s u y)

theorem slack_eq (he : tagAt R z = τ) (w : ℝ) :
    slack P V μ hμ weighted α R seed z w = bill P V z τ w outNum := by
  subst τ
  rw [slack,fee_read,raw_evaluate,proxy_evaluate]
  simp_rw [charge_eq]
  rfl

end
end IntervalSums.TurnRead.Physical.Direct
