/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable tests of physical transcript rows on arbitrary neighboring blocks
-/
namespace IntervalSums.Signed.Gram.BlockPlan
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision Anchor.Subdivision.Slice
  Anchor.Subdivision.Slice.Rational

variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (p : BlockPlan n)
    {a D d f s b U : ℕ} {hU : 0 < U}

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)

def combine (a B : ℕ) (gate : Sequences a B → ℚ) (factor : Sequences a B → ℕ → ℕ → ℚ) :
    Test TreeLabel :=
  letI : Fintype (Sequences a B) := Enumerate.Turn.alphabet (Enumerate.rows _ B)
  Test.total fun v => (p.batch a (factor v)).times (gate v)

theorem combine_eq {B B' : ℕ} {gate : Sequences a B → ℚ} {gate' : Sequences a B' → ℚ}
    {factor : Sequences a B → ℕ → ℕ → ℚ} {factor' : Sequences a B' → ℕ → ℕ → ℚ}
    (hb : B = B') (hg : ∀ v w, HEq v w → gate v = gate' w)
    (hf : ∀ v w, HEq v w → ∀ i j, factor v i j = factor' w i j) :
    p.combine (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) a B gate factor =
    Test.total (fun v => (p.batch a (factor' v)).times (gate' v)) := by
  subst B'
  rw [show gate = gate' from funext (fun v => hg v v HEq.rfl)]
  rw [show factor = factor' from funext (fun v =>
    funext (fun i => funext (hf v v HEq.rfl i)))]
  unfold combine
  rw [show Enumerate.Turn.alphabet (Enumerate.rows ((perfect a).size+1) B) =
    (inferInstance : Fintype (Sequences a B)) from Subsingleton.elim _ _]

variable (t : Comparison.Seed U hU) (F : ℕ → ℝ)
    {C : Anchor.Cell} (u : Slice.Row a D d f C s b U)

noncomputable def model : Test TreeLabel :=
  Test.total fun v : u.Lists =>
    (p.batch a (fun i j => u.factor t v i (F j))).times (u.gate (2^f) v)

local notation "read" => p.model (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) t F u

theorem model_bits : Bits (read).read := by
  classical
  dsimp only [model,Test.total,Test.times,test]
  apply Bits.sumOf
  intro v
  apply Bits.scale
  · exact p.batch_bits _ _ (fun i j => Bit.indicator _)
  exact Bit.indicator _

theorem model_states (h : Comparison.Pivot.Scale (perfect a) (perfect a).size a b s) :
    (read).states ≤ 2 ^ (4*Comparison.Pivot.walks s b) := by
  have hh := u.seek_states_le h
  simp only [Fintype.card_sigma, SeekState,Fintype.card_prod,Fintype.card_bool,sum_const,
    card_univ,smul_eq_mul] at hh
  exact (Test.states_total_le _ (fun v => p.batch_states _ _)).trans hh

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem model_eval (hk : a ≤ k) {j : ℕ} (hj : j ∈ R.occupied p.height)
    (hp : RankData.Cuts.Nearby p.side (R.index p.height p.cut) j)
    {z : ℕ → ℝ} {g : ℝ} (hz : z = coords (R.block p.height j) a F)
    (W : Witness z D a d f (perfect a).size g C) (h : Monotone z) :
    ((p.model t F u).eval x : ℝ) = Indexed.compress (W.rows h s b t) (some u) := by
  refine Eq.trans ?_ (u.tensor t W h)
  rw [model,Test.eval_total,W.scale]
  refine congrArg Rat.cast (sum_congr rfl fun v _ => ?_)
  rw [Test.eval_times,batch_value p _ _ hx hr hk hj hp,hz]
  rfl

variable (T : ℕ → ℚ) (c : Slice.Rational.Cell) (w : Slice.Row a D d f c.real s b U)

def reader : Test TreeLabel :=
  p.combine a (Transcript.sites c w).card (Transcript.gate c w)
    (fun v i j => Transcript.factor c w t v i (T j))

theorem reader_eq (hT : ∀ i, (T i:ℝ) = F i) :
    p.reader (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) t T c w =
      p.model t F w := by
  rw [← funext hT]
  exact p.combine_eq (gate' := w.gate (2^f)) (factor' := fun v i j => w.factor t v i (T j))
    (card_eq (Transcript.sites_eq c w)) (Transcript.gate_eq c w)
    (fun v q hv i j => Transcript.factor_eq c w t v q hv i (T j))

end IntervalSums.Signed.Gram.BlockPlan
