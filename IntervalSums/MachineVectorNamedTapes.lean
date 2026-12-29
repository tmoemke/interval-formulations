/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorBudgetRational

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The printed formulation with the original address order and arc names

Both branches give a table of estimates, a vector of charges and a
budget. The expanded graph is always constructed from the input graph.
Its edge names contain the original edge name followed by the two
counter states. The output score rows follow the input address list.
-/

namespace IntervalSums.Machine.VectorLP
open Signed.Gram.Parameters CutGraph CutLocal Dyadic Words SumProgram Multitape VectorBudget Mixed
open CutPaths Layered

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 65536

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    [Fintype I] [Fintype C] [DecidableEq C] [Fintype G]
    [Nonempty I] [Fintype D] [Fintype Y] [Nonempty C] [DecidableEq V]

theorem namedSpecification (μ : I → ℚ) (r : Exponent)
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) :
    ∃ T ω δ, (program p (bits p r) T ω δ).encode = result p μ r ∧
      Good p (program p (bits p r) T ω δ) (fun i => (μ i:ℝ)) r := by
  have hm := maximum_good p (fun i => (μ i:ℝ)) r
    (fun i => by exact_mod_cast hμ i) (by exact_mod_cast hs)
  rw [bits_eq,result]
  split
  next h => rw [if_pos h]; exact ⟨_,_,_,rfl,hm⟩
  next h =>
    rw [if_neg h]
    have hr : Anchor.AtMost (exponent r) r := by
      cases r with
      | one => exact le_rfl
      | finite x _ => exact Nat.le_ceil x
      | infty => exact False.elim (h rfl)
    by_cases hz : finiteCase p (exponent r)
    · rw [show W p (exponent r) = F p (exponent r) from if_pos hz,selected,if_pos hz]
      exact ⟨_,_,_,rfl,average_good p μ _ r (fun i => (hμ i).le) hs
        (Nat.pos_of_ne_zero h) hr⟩
    rw [show W p (exponent r) = U p from if_neg hz,selected,if_neg hz]
    exact ⟨_,_,_,rfl,hm⟩
end

variable {ι : Type} {n : ι → ℕ} {V G Y C I D A : ι → Type}
    [∀ i, Fintype (G i)] [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Power)


variable [∀ i, Fintype (V i)] [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (I i)]

/-- One finite control works simultaneously for the finite and maximum
norms and all dimensions. The score routine is uniform on the rational
cube. The bound includes printing and applies also to infeasible graphs. -/
theorem namedTapes (he : Signed.evaluator p) (hμ : ∀ i q, 0 < μ i q) (hs : ∀ i, ∑ q, μ i q = 1) :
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
        ∃ (T₀ : Tables (C i) (I i)) (ω : I i → ℚ) (δ : ℚ),
          let s := program z B T₀ ω δ
          s.ds = (p i).ds ∧
          s.graph.plan.edge = Path.Counter.edgeName (p i).edge (p i).cs.data ∧
          s.graph.plan.node = Path.Counter.nodeName (p i).node (p i).cs.data ∧
          Approx (p i).X.query (fun a => (μ i a:ℝ)) (r i).real (p i).ε
            (convexHull ℝ (Set.range fun y =>
              (incidence ((p i).P.arc y), ((p i).X.build (p i).ε).actual y)))
            (s.projection unit) ∧
          ∃ j : ℕ, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams s.encode [])) ∧
            ∀ a ≤ j, ∀ b, tm.run a src = some b →
              (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  have h := rational_pt p μ r he
  unfold rationalCost at h
  obtain ⟨q,k,hq⟩ := atTapes (p := fun i => (r i).real) (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) (fun _ => rfl) h
  refine ⟨q,k,fun i => ⟨canonicalRows (p i) (r i).real,?_⟩⟩
  obtain ⟨T₀,ω,δ,hout,hgood⟩ := namedSpecification (p i).canonical (μ i) (r i).real (hμ i) (hs i)
  refine ⟨T₀,ω,δ,rfl,rfl,rfl,hgood,?_⟩
  rw [hout]
  exact hq i

end IntervalSums.Machine.VectorLP
