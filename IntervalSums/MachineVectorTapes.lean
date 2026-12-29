/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorNorm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The vector formulation on four tapes

Input comprises the ordinary graph, its increments, rational endpoints
and scales, score descriptions, query weights and accuracy. The only
exponent datum is a binary integer, zero for infinity and otherwise
the ceiling. The machine chooses its branch after computing all slot
bounds. The output encodes the rational sparse network formulation.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal Dyadic Words SumProgram Multitape VectorBudget Mixed

variable {ι : Type} {n : ι → ℕ} {V G Y C I D A : ι → Type}
    [∀ i, Fintype (G i)] [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Exponent)

noncomputable def source (i : ι) := input (p i) (μ i) (exponent (r i))

noncomputable def cost (i : ι) :=
  VectorBudget.budget (source p μ r i) (p i).canonical.u (Fintype.card (I i)) (Fintype.card (C i))
    (bits (p i).canonical (r i))

theorem pt (he : Signed.evaluator p) :
    PT (cost p μ r) (source p μ r)
      (fun i => result (p i).canonical (μ i) (r i)) := by
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let B := fun i => bits (p i).canonical (r i)
  have h := PT.id (budgetShort (source p μ r) u m d B)
  unfold source input at h
  exact result_pt (p := fun i => (p i).canonical) he (raw_pt h.right.right)
    h.right.left h.left (budgetCount (source p μ r) u m d B)

variable [∀ i, Fintype (V i)] [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (I i)]

/-- One finite control works simultaneously for the finite and maximum
norms and all dimensions. The score routine is uniform on the rational
cube. The bound includes printing and applies also to infeasible graphs. -/
theorem tapes (he : Signed.evaluator p) (hμ : ∀ i q, 0 < μ i q) (hs : ∀ i, ∑ q, μ i q = 1) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := source p μ r i
      let z := (p i).canonical
      let tm := compile q.machine
      let src := setup (q.start,streams w [])
      let d := Fintype.card (C i)
      let B := bits z (r i)
      let Q := 1/((p i).ε:ℝ)
      let N := CutSize.inputSize (p i).X (p i).P + 2
      let L := solverSize w z.u (Fintype.card (I i)) d
      let T := (L:ℝ) ^ (k * (d * Q * CutSize.factor L d (r i) Q))
      (Fintype.card (Fin (n i+1) × Edge (G i) (C i) z.u B):ℝ) + 1 ≤
          CutSize.bound N d Q (CutSize.factor N d (r i) Q) ∧
        ∃ s : Sparse (V i) (G i) (C i) (D i) z.u B (n i),
          Good z s (fun a => (μ i a:ℝ)) (r i) ∧
          ∃ j : ℕ, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams s.encode [])) ∧
            ∀ a ≤ j, ∀ b, tm.run a src = some b →
              (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  have h := pt p μ r he
  unfold cost at h
  obtain ⟨q,k,hq⟩ := atTapes (p := r) (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) (fun _ => rfl) h
  refine ⟨q,k,fun i => ⟨canonicalRows (p i) (r i),?_⟩⟩
  obtain ⟨s,hout,hgood⟩ := specification (p i).canonical (μ i) (r i) (hμ i) (hs i)
  refine ⟨s,hgood,?_⟩
  rw [hout]
  exact hq i

end IntervalSums.Machine.VectorLP
