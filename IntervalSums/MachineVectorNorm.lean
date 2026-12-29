/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorSelect
public import IntervalSums.MachineVectorBudgetRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One control for all exponents

The input gives the ceiling of a finite exponent, with zero reserved
for the maximum norm. No machine arithmetic on a real exponent occurs.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass Path.Counter

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}
open VectorBudget Mixed

noncomputable def exponent : Exponent → ℕ
  | .one => 1
  | .finite t _ => ⌈t⌉₊
  | .infty => 0

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    (μ : I → ℚ) (r : Exponent) [Fintype I] [Fintype C]

noncomputable def bits := widthAt (Fintype.card I) (Fintype.card C) p.u r p.ε

theorem bits_eq : bits p r = if exponent r = 0 then U p else W p (exponent r) := by
  cases r with
  | one => rfl
  | finite x hx =>
    have hp : ⌈x⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (zero_lt_one.trans hx)).ne'
    rw [exponent,if_neg hp]
    rfl
  | infty => rfl

variable [DecidableEq C]

noncomputable def result :=
  if exponent r = 0 then (maximum p).encode else selected p μ (exponent r)

theorem specification [Fintype G] [Fintype D] [Fintype Y] [Nonempty C] [Nonempty I]
    [DecidableEq V] (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) :
    ∃ s : Sparse V G C D p.u (bits p r) n,
      s.encode = result p μ r ∧ Good p s (fun i => (μ i : ℝ)) r := by
  unfold result
  by_cases h : exponent r = 0
  · rw [show bits p r = U p from (bits_eq p r).trans (if_pos h),if_pos h]
    exact ⟨maximum p,rfl,maximum_good p _ r (fun i => by exact_mod_cast hμ i)
      (by exact_mod_cast hs)⟩
  · rw [show bits p r = W p (exponent r) from (bits_eq p r).trans (if_neg h),if_neg h]
    apply correct p μ _ r hμ hs (Nat.pos_of_ne_zero h)
    cases r with
    | one => exact le_rfl
    | finite x _ => exact Nat.le_ceil x
    | infty => exact False.elim (h rfl)
end

variable [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)] {r : ι → Exponent}

theorem result_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hq : PT R x (fun i => field (exponent (r i))))
    (hs : Bound R (fun i => states (p i) (bits (p i) (r i)))) :
    PT R x (fun i => result (p i) (μ i) (r i)) := by
  let b := fun i => decide (exponent (r i) = 0)
  have hb : PT R x (fun i => [b i]) := by
    apply (hq.same (PT.const h.input (field 0))).eq
    intro i
    simp only [b,List.cons.injEq,and_true]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,decide_eq_true_iff]; exact
      ⟨fun h => Codec.nat.injective h,fun h => congrArg field h⟩)
  apply hb.split
  · let idx := fun s : {i // b i = false} => s.val
    have hu (s : {i // b i = false}) : exponent (r (idx s)) ≠ 0 :=
      of_decide_eq_false s.property
    have hs' : Bound (R ∘ idx)
        (fun s => states (p (idx s)) (W (p (idx s)) (exponent (r (idx s))))) := by
      apply (hs.pull idx).mono
      intro s
      rw [bits_eq,if_neg (hu s)]
    exact (selected_pt (p := fun s => p (idx s)) (Reward.reindex he idx)
      (h.pull idx) (hw.pull idx) (hq.pull idx) hs').eq (fun s => by
        unfold result
        exact (if_neg (hu s)).symm)
  · let idx := fun s : {i // b i = true} => s.val
    have hu (s : {i // b i = true}) : exponent (r (idx s)) = 0 :=
      of_decide_eq_true s.property
    have hs' : Bound (R ∘ idx) (fun s => states (p (idx s)) (U (p (idx s)))) := by
      apply (hs.pull idx).mono
      intro s
      rw [bits_eq,if_pos (hu s)]
    exact (uniform_pt (p := fun s => p (idx s)) (Reward.reindex he idx)
      (h.pull idx) hs').eq (fun s => (if_pos (hu s)).symm)

end IntervalSums.Machine.VectorLP
