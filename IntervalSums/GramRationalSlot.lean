/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalTranscript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Padded physical tests

One symbol omits the location and supplies the constant one. In particular
a missing location needs no fictitious occupied block or descriptor. At a
present location the test uses the same transcript type as the layout.
-/
namespace IntervalSums.Signed.Gram
open Flow.TreeGram Flow.TreeGram.Automaton Decorated Comparison.Pivot.Band
  Anchor.Subdivision Upper Upper.NamedKey Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

set_option genInjectivity false in
structure SlotData (n : ℕ) (T : Type) where
  loc : BlockPlan n
  coord : ℕ → ℚ
  seed : T
  d : ℕ
  f : ℕ
  cell : Slice.Rational.Cell

abbrev SlotPlan (n M : ℕ) {m : ℕ} (j : Fin (IntervalSums.Full.cap m)) :=
  SlotData n (Comparison.Seed (U M j.val) (pos_U M j.val))

namespace SlotPlan
variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ} {j : Fin (IntervalSums.Full.cap m)}
    (p : SlotPlan n M j) (B : Allocation (m-j.val/2))

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)

noncomputable def header : PhysicalHeader := ⟨p.d,p.f,p.cell.real⟩

abbrev Entry := Option (B.PhysicalRow M j.val p.header)

def read (u : p.Entry B) : Test TreeLabel :=
  if B.selected = 0 then Test.fixed 1 else
  match u with
  | none => Test.fixed 1
  | some w =>
    let v : Slice.Row (m-j.val/2) (D M j.val) p.d p.f p.cell.real
        B.selected B.excess (U M j.val) := w
    p.loc.reader p.seed p.coord p.cell v

local notation "run" => p.read (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) B

theorem read_none : (run) none = Test.fixed 1 := by simp [read]

theorem read_bits (u : p.Entry B) : Bits ((run) u).read := by
  cases u with
  | none => rw [read_none]; exact Bits.constant Bit.one
  | some w =>
    unfold read
    by_cases hs : B.selected = 0
    · rw [if_pos hs]; exact Bits.constant Bit.one
    dsimp only
    rw [if_neg hs]
    rw [BlockPlan.reader_eq _ _ (fun i => (p.coord i:ℝ)) _ _ _ (fun _ => rfl)]
    apply BlockPlan.model_bits

theorem read_states (u : p.Entry B) : ((run) u).states ≤ 2 ^ rowBits B := by
  cases u with
  | none => rw [read_none,Test.states_fixed]; exact Nat.two_pow_pos _
  | some w =>
    unfold read
    split
    · rw [Test.states_fixed]; exact Nat.two_pow_pos _
    next hs =>
      dsimp only
      rw [BlockPlan.reader_eq _ _ (fun i => (p.coord i:ℝ)) _ _ _ (fun _ => rfl)]
      exact BlockPlan.model_states _ _ _ _ (perfect_scale B (Nat.pos_of_ne_zero hs))

variable {Ω : Type} (A₀ : Origin M Ω j)
    {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

def Captures (ω : Ω) (R : RankData n H) :=
  ∃ i, i ∈ R.occupied p.loc.height ∧
    RankData.Cuts.Nearby p.loc.side (R.index p.loc.height p.loc.cut) i ∧
    A₀.z ω = coords (R.block p.loc.height i) (m-j.val/2) (fun u => (p.coord u:ℝ))

include hx hr in
theorem read_eval (hs : 0 < B.selected) (hh : p.header = A₀.H)
    (ht : p.seed = A₀.seed) (hk : m-j.val/2 ≤ k) (ω : Ω) (hp : p.Captures A₀ ω R)
    (w : B.PhysicalRow M j.val A₀.H) :
    ((p.read B (some (hh.symm ▸ w))).eval x : ℝ) =
      physical B A₀.H A₀.W A₀.hz A₀.seed ω (some w) := by
  obtain ⟨i,hi,hb,hz⟩ := hp
  rcases A₀ with ⟨H₀,z,g,W,hz',t⟩
  change p.header = H₀ at hh
  change p.seed = t at ht
  subst H₀ t
  dsimp only [read]
  rw [if_neg hs.ne']
  rw [BlockPlan.reader_eq _ _ (fun i => (p.coord i:ℝ)) _ _ _ (fun _ => rfl)]
  exact BlockPlan.model_eval _ _ _ _ hx hr hk hi hb hz (W ω) (hz' ω)

end SlotPlan
end IntervalSums.Signed.Gram
