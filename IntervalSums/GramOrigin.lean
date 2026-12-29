/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Translating origin marks to rows

Each row machine needs only a common ancestor cut and a list of relative
mark addresses. The first lemma also covers constant fillers.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Signed.Gram Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n H E k : ℕ} {Ω S A I Z : Type} {j : Fin (Full.cap m)}
    {Y : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} (A₀ : Origin P Ω j)
    (x : Ω → Flow.Tree (Decor Y X δ H E (TurnRead.rules k))) (g : Ω → Prop)

private theorem row_value (B : Allocation (m-j.val/2)) (ω : Ω)
    (u : B.PhysicalRow P j.val A₀.H) :
    let w : Slice.Row (m-j.val/2) (D P j.val) A₀.H.d A₀.H.f A₀.H.c B.selected B.excess
      (U P j.val) := u
    ((∑ v : w.Lists, w.gate (2^A₀.H.f) v *
      ∏ i ∈ range (perfect (m-j.val/2)).size, w.factor A₀.seed v i (A₀.z ω i) : ℚ) : ℝ) =
      physical B A₀.H A₀.W A₀.hz A₀.seed ω (some u) := by
  intro w
  rw [← (A₀.W ω).scale]
  exact w.tensor A₀.seed (A₀.W ω) (A₀.hz ω)

theorem readable_constant (hv : ∀ ω ω', g ω → g ω' → A₀.z ω = A₀.z ω') :
    Readable x g A₀ := by
  intro B _ c
  by_cases h : ∃ ω, g ω
  · obtain ⟨ω,hω⟩ := h
    cases c with
    | none => exact Under.zero
    | some u =>
      let w : Slice.Row (m-j.val/2) (D P j.val) A₀.H.d A₀.H.f A₀.H.c B.selected B.excess
          (U P j.val) := u
      rw [show (fun y => physical B A₀.H A₀.W A₀.hz A₀.seed y (some u)) =
          (fun y => Indexed.compress ((A₀.W y).rows (A₀.hz y) B.selected B.excess A₀.seed)
            (some w)) from rfl]
      simp_rw [w.compressed]
      refine (Under.indicator (x := x) (g := g) (d := rowBits B)
        (w.supports (A₀.g ω) (Slice.counts _ (A₀.z ω) w.sites) ∧
        ∀ i < (perfect (m-j.val/2)).size, w.replies A₀.seed i (A₀.z ω i))).congr ?_
      intro ω' hω'
      rw [hv ω ω' hω hω',(A₀.W ω).scale,(A₀.W ω').scale]
  exact Under.vacuous (not_exists.mp h)

variable (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar Y X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)

include hx hr in
theorem readable_marks (T : ℕ → ℝ) (r : Fin (n+1)) (h d : ℕ) (u : ℕ → ℕ)
    (hh : h ≤ H+1) (hd : d ≤ k)
    (hu : ∀ i < (perfect (m-j.val/2)).size, u i ≤ 2^d)
    (he : ∀ ω, g ω → ∀ i < (perfect (m-j.val/2)).size,
      A₀.z ω i = T (((R ω).block h ((R ω).index h r)).mark (2^d) (u i))) :
    Readable x g A₀ := by
  intro B hb c
  cases c with
  | none => exact Under.zero
  | some a =>
    let w : Slice.Row (m-j.val/2) (D P j.val) A₀.H.d A₀.H.f A₀.H.c B.selected B.excess
        (U P j.val) := a
    refine Under.mk (sumOf fun v : w.Lists =>
      (markBatch r h (range (perfect (m-j.val/2)).size) (fun _ => d) u
        (fun i z => w.factor A₀.seed v i (T z))).scale (w.gate (2^A₀.H.f) v))
      (w.states_le (perfect_scale B hb)) ?_ ?_
    · apply Bits.sumOf
      intro v
      apply Bits.scale
      · apply Bits.markBatch
        intro i hi t
        exact Bit.indicator _
      exact Bit.indicator _
    intro ω hω
    rw [← row_value A₀ B ω a,sumOf_value]
    refine congrArg Rat.cast (sum_congr rfl fun v _ => ?_)
    rw [scale_value,markBatch_value _ _ (hx ω hω) (hr ω hω) _ _ _ _ hh
      (fun _ _ => hd) (fun i hi => hu i (mem_range.mp hi))]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi =>
      congrArg (w.factor A₀.seed v i) (he ω hω i (mem_range.mp hi)).symm)

end
end IntervalSums.Upper.NamedKey.GridFit.Origin
