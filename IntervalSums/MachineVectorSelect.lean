/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorCorrect
public import IntervalSums.MachineVectorBudgetRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing the two widths before constructing either formulation

The exponent q is a binary input. On the finite branch it is bounded
by the slot height. Even if q has very large value the machine only
constructs the power of ε/4 on that branch.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass Path.Counter

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}
open VectorBudget Mixed

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    (μ : I → ℚ) (q : ℕ)

def input := Frame.encode (field q) (Frame.encode (weights p μ) (raw p))

variable [Fintype I] [Fintype C] [DecidableEq C]

abbrev finiteCase := useFinite (Fintype.card I) (Fintype.card C) p.u q p.ε
def W := VectorBudget.width (Fintype.card I) (Fintype.card C) p.u q p.ε

def selected := if finiteCase p q then (average p μ q).encode else (maximum p).encode

theorem correct [Fintype G] [Fintype D] [Fintype Y] [Nonempty C] [Nonempty I]
    [DecidableEq V] (r : Exponent) (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hq : 0 < q) (hr : Anchor.AtMost q r) :
    ∃ s : Sparse V G C D p.u (W p q) n,
      s.encode = selected p μ q ∧ Good p s (fun i => (μ i : ℝ)) r := by
  by_cases h : finiteCase p q
  · have hw : W p q = F p q := if_pos h
    rw [hw,selected,if_pos h]
    exact ⟨average p μ q,rfl,average_good p μ q r (fun i => (hμ i).le) hs hq hr⟩
  · have hw : W p q = U p := if_neg h
    rw [hw,selected,if_neg h]
    exact ⟨maximum p,rfl,maximum_good p _ r (fun i => by exact_mod_cast hμ i)
      (by exact_mod_cast hs)⟩
end

variable [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)] {q : ι → ℕ}

theorem selected_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hq : PT R x (fun i => field (q i)))
    (hs : Bound R (fun i => states (p i) (W (p i) (q i)))) :
    PT R x (fun i => selected (p i) (μ i) (q i)) := by
  let b := fun i => decide (finiteCase (p i) (q i))
  have hb : PT R x (fun i => [b i]) :=
    testPT (upto_pt h) (queries h) (dimension h) (epsilon h) hq
  apply hb.split
  · let idx := fun s : {i // b i = false} => s.val
    have hu (s : {i // b i = false}) : ¬ finiteCase (p s.val) (q s.val) :=
      of_decide_eq_false s.property
    have hs' : Bound (R ∘ idx) (fun s => states (p s.val) (U (p s.val))) := by
      apply (hs.pull idx).mono
      intro s
      rw [show W (p (idx s)) (q (idx s)) = U (p s.val) from if_neg (hu s)]
    exact (uniform_pt (p := fun s => p (idx s)) (Reward.reindex he idx)
      (h.pull idx) hs').eq (fun s => by rw [selected,if_neg (hu s)])
  · let idx := fun s : {i // b i = true} => s.val
    have hu (s : {i // b i = true}) : finiteCase (p s.val) (q s.val) :=
      of_decide_eq_true s.property
    have hs' : Bound (R ∘ idx) (fun s => states (p s.val) (F (p s.val) (q s.val))) := by
      apply (hs.pull idx).mono
      intro s
      rw [show W (p (idx s)) (q (idx s)) = F (p s.val) (q s.val) from if_pos (hu s)]
    have hb' : Bound (R ∘ idx) (q ∘ idx) :=
      ((upto_pt h).tickDigits.count_bound.pull idx).mono
        (fun s => q_le (p s.val).positive (p s.val).atMostOne (hu s))
    exact (finite_pt (p := fun s => p (idx s)) (Reward.reindex he idx)
      (h.pull idx) (hw.pull idx) (hq.pull idx) hb' hs').eq (fun s => by
        rw [selected,if_pos (hu s)])

end IntervalSums.Machine.VectorLP
