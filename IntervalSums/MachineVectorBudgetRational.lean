/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorTapes
public import IntervalSums.MachineGramParams

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The vector formulation with a rational exponent on the input tape -/
namespace IntervalSums.Machine.VectorLP
open Signed.Gram.Parameters CutGraph CutLocal Dyadic Words SumProgram Multitape VectorBudget Mixed

variable {ι : Type} {n : ι → ℕ} {V G Y C I D A : ι → Type}
    [∀ i, Fintype (G i)] [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Power)


noncomputable def rationalSource (i : ι) :=
  Frame.encode (ratField (GramLP.exponent (r i)))
    (Frame.encode (weights (p i) (μ i)) (raw (p i)))

theorem power_ceil (t : Power) : ⌈GramLP.exponent t⌉₊ = exponent t.real := by
  cases t <;> simp [GramLP.exponent,Power.real,exponent,Scale.Rational.ceil_cast]

theorem power_pt {R : ι → ℕ} {x : ι → Tape}
    (h : PT R x (fun i => ratField (GramLP.exponent (r i)))) :
    PT R x (fun i => field (exponent (r i).real)) :=
  h.ceilRat.eq fun i => congrArg field (power_ceil (r i))

noncomputable def rationalCost (i : ι) :=
  VectorBudget.budget (rationalSource p μ r i) (p i).canonical.u (Fintype.card (I i)) (Fintype.card (C i))
    (bits (p i).canonical (r i).real)

theorem rational_pt (he : Signed.evaluator p) :
    PT (rationalCost p μ r) (rationalSource p μ r)
      (fun i => result (p i).canonical (μ i) (r i).real) := by
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let B := fun i => bits (p i).canonical (r i).real
  have h := PT.id (budgetShort (rationalSource p μ r) u m d B)
  unfold rationalSource at h
  exact result_pt (p := fun i => (p i).canonical) he (raw_pt h.right.right)
    h.right.left (power_pt r h.left) (budgetCount (rationalSource p μ r) u m d B)

variable [∀ i, Fintype (V i)] [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (I i)]

/-- One finite control works simultaneously for the finite and maximum
norms and all dimensions. The score routine is uniform on the rational
cube. The bound includes printing and applies also to infeasible graphs. -/
theorem rationalTapes (he : Signed.evaluator p) (hμ : ∀ i q, 0 < μ i q) (hs : ∀ i, ∑ q, μ i q = 1) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := rationalSource p μ r i
      let z := (p i).canonical
      let tm := compile q.machine
      let src := setup (q.start,streams w [])
      let d := Fintype.card (C i)
      let B := bits z (r i).real
      let Q := 1/((p i).ε:ℝ)
      let N := CutSize.inputSize (p i).X (p i).P + 2
      let L := solverSize w z.u (Fintype.card (I i)) d
      let T := (L:ℝ) ^ (k * (d * Q * CutSize.factor L d (r i).real Q))
      (Fintype.card (Fin (n i+1) × Edge (G i) (C i) z.u B):ℝ) + 1 ≤
          CutSize.bound N d Q (CutSize.factor N d (r i).real Q) ∧
        ∃ s : Sparse (V i) (G i) (C i) (D i) z.u B (n i),
          Good z s (fun a => (μ i a:ℝ)) (r i).real ∧
          ∃ j : ℕ, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams s.encode [])) ∧
            ∀ a ≤ j, ∀ b, tm.run a src = some b →
              (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  have h := rational_pt p μ r he
  unfold rationalCost at h
  obtain ⟨q,k,hq⟩ := atTapes (p := fun i => (r i).real) (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) (fun _ => rfl) h
  refine ⟨q,k,fun i => ⟨canonicalRows (p i) (r i).real,?_⟩⟩
  obtain ⟨s,hout,hgood⟩ := specification (p i).canonical (μ i) (r i).real (hμ i) (hs i)
  refine ⟨s,hgood,?_⟩
  rw [hout]
  exact hq i

end IntervalSums.Machine.VectorLP
