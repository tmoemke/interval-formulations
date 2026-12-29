/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalPosition
public import IntervalSums.GramRationalGrid
public import IntervalSums.TurnPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a frame from the tuple and the header skeleton

The two endpoint cells are immaterial to the transcript readers. The
common exponent and the displacement from the reference cut recover
the root cell. Absent entries get a fixed dummy cell.
-/
namespace IntervalSums.Signed.Gram.FramePlan
open Flow.TreeGram.Automaton Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.Uniform RankData

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 450000
set_option quotPrecheck false

variable {n m M : ℕ}

def root (y : ℚ) (f j : ℕ) : Anchor.Subdivision.Slice.Rational.Cell :=
  ⟨((⌊y / 2^f⌋₊ + j - 2 : ℕ) : ℚ)*2^f,2^(f+1),by positivity⟩

theorem root_eq (y : ℚ) (f j : ℕ) :
    (root y f j).real =
      (⟨((⌊(y : ℝ) / 2^f⌋₊ + j - 2 : ℕ) : ℝ)*2^f,2^(f+1),by positivity⟩ : Anchor.Cell) := by
  simp only [root,Anchor.Subdivision.Slice.Rational.Cell.real,← Scale.Rational.floor_cast]
  push_cast
  rfl

variable (C : Cuts) (u : ℕ) (T : ℕ → ℕ → ℚ)

def fromKey (M : ℕ) (W : Skeleton n m 16) : FramePlan n m M 16 :=
  fun s b i =>
    let h := Cuts.levelAt u i
    let a : BlockPlan n := ⟨C.addressCut n b i,h,Cuts.addressSide b i⟩
    match W (position b i,i.1) with
    | none => ⟨a,T h,s i.1,0,0,root 0 0 0⟩
    | some z =>
      let f := z.2.1.2.val
      ⟨a,T h,s i.1,Anchor.localBits (Upper.D M z.1.1.val),f,
        root (T h (C.ref Cuts.colors b i)) f z.2.2.val⟩

variable {Ω I : Type} [Fintype I] {H : ℕ} (node : Ω → Option (Cuts.Realized n H m u C))
    (d : Heights n I H) (hn : 0 < n) (ht : ∀ h j, (T h j : ℝ) = d.T h j)
    (w : Context n m M (ExpandedPositions.width 16 m))

local notation "a₀" => Cuts.placement node d hn
local notation "W₀" => skeleton (e := 16) w.1

include ht in
theorem fits (b : Fin 16) (i : Source m) :
    SlotPlan.Fits a₀ w C u b i (fromKey C u T M W₀ w.2 b i) := by
  unfold SlotPlan.Fits
  dsimp only [fromKey,skeleton]
  cases he : w.1 (position b i) i.1 with
  | none =>
    refine ⟨rfl,ht _,rfl,?_⟩
    intro z hz
    contradiction
  | some z =>
    refine ⟨rfl,ht _,rfl,?_⟩
    intro y hy
    cases Option.some.inj hy
    dsimp only [Option.map_some,stub,SlotPlan.header]
    rw [root_eq,ht]
    rfl

variable {E k : ℕ} {S A Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}
    (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k))) (g : Ω → Prop)
    (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar P X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)
    (hk : m ≤ k)

include ht hx hr hk in
theorem covers
    (hw : ∀ ω, g ω → W₀ = skeleton ((a₀).choose M ω))
    (hn' : ∀ ω, g ω → ∀ r, node ω = some r → r.X = R ω)
    (b : Fin 16) (i : Source m) :
    (fromKey C u T M W₀ w.2 b i).Covers g x ((a₀).data w b i) :=
  SlotPlan.covers_node x g R hx hr hk w node d hn _ b
    (fits C u T node d hn ht w b) (Placement.filler _ _) hw hn' i

section

variable {L D K : ℕ} {Y : Instance n A S I Z} {X₀ : Fin n → A → ℕ} {δ₀ : ℝ}

local notation "Tuple" => Decor Y X₀ δ₀ L D (TurnRead.rules K)

def coded (M : ℕ) (v : Tuple) (W : Skeleton n m 16) : FramePlan n m M 16 :=
  fromKey ⟨(src v).1.lo.val,(src v).1.hi.val+1,pivotAt v⟩ (src v).1.level.val T M W

def direct (v : Tuple) (W : FullKey n m M 16) : FramePlan n m M 16 :=
  coded T M v (skeleton W)

omit [Fintype I] in
theorem direct_eq (v : Tuple) (W : FullKey n m M 16) :
    direct T v W = coded T M v (skeleton W) := rfl

end

end IntervalSums.Signed.Gram.FramePlan
