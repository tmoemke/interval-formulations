/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorGroups
public import IntervalSums.MachineVectorBudgetPT
public import IntervalSums.MachineVectorSparse
public import IntervalSums.MachineRatPTPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing the averaged formulation from rational query weights
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass Path.Counter

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}
open VectorBudget CutDyadic

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    [Fintype I] [Fintype C] (μ : I → ℚ) (q : ℕ)

def finiteTable :=
  CutConstruct.generate p.X.g n (height p.u) (resolution p.ε) p.Z.a p.Z.b
    p.prepared.lev μ ((p.ε/4)^q)

def F := finiteWidth (Fintype.card I) (Fintype.card C) p.u q p.ε

theorem finite_length (c : C) (j : ℕ) :
    (finiteTable p μ q c j).length = 2^F p q := by
  rw [finiteTable,CutConstruct.generate,CutTables.length_tables]
  rfl

def average := program p (F p q) (finiteTable p μ q) μ ((p.ε/4)^q)
end

variable [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] {q : ι → ℕ}

theorem finite_book (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hδ : PT R x (fun i => ratField (((p i).ε/4)^(q i))))
    (hb : Bound R (fun i => 2^(F (p i) (q i)))) :
    PT R x (fun i => book (p i) (finiteTable (p i) (μ i) (q i))) := by
  have gr := groups_pt h hw
  have t := h
  unfold data at t
  exact book_pt h (Generate.pt (a := fun i => (p i).Z.a) (b := fun i => (p i).Z.b)
    (g := fun i => (p i).X.g) (n := n) (scale := fun i => (p i).Z.scale) (ω := μ)
    (fun i => Signed.ordered (p i).qs) (fun i => Signed.ordered (p i).cs)
    gr (upto_pt h) (epsilon h) hδ (slotValues t.right.right.right.left) hb)

variable [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]

theorem finite_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hq : PT R x (fun i => field (q i))) (hq' : Bound R q)
    (hs : Bound R (fun i => states (p i) (F (p i) (q i)))) :
    PT R x (fun i => (average (p i) (μ i) (q i)).encode) := by
  have e := epsilon h
  have hδ := (e.divRat (b := fun _ => 4) (PT.const h.input _)).powRat (hq.ticksNat hq')
  have hf := finitePT (upto_pt h) (queries h) (dimension h) e hδ
  exact graph_pt he h hf hs (fun i => finite_length (p i) (μ i) (q i))
    (finite_book h hw hδ (bound hs)) hw hδ

end IntervalSums.Machine.VectorLP
