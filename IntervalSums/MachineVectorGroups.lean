/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorGraph
public import IntervalSums.MachineVectorBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Grouping query endpoints and preparing the common book

The LP uses the query weights themselves. The same grouping works
with the constant vector of ones for the uniform branch.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass Path.Counter

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)
    (μ : I → ℚ)

def row (c : C) := table (grouped μ p.Z.a p.Z.b p.Z.scale p.X.g c) p.qs.data

def groups := table (row p μ) p.cs.data
end

theorem row_group {c : (i : ι) → C i}
    (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hr : PT R x (fun i => table
      (Dyadic.raw (p i).key (p i).Z.a (p i).Z.b (p i).Z.scale (c i)) (p i).qs.data)) :
    PT R x (fun i => row (p i) (μ i) (c i)) := by
  let qs := fun i => (p i).qs.data
  let idx := fun j : StepIndex qs => j.1
  unfold data at h
  unfold weights at hw
  have z := hr.localInput
  have r := z.left
  unfold Dyadic.raw at r
  have w := (z.right.comp (hw.pull idx)).indirect (v := record qs)
    (z.right.comp (h.right.left.pull idx)) r.left
    (fun s => (p (idx s)).key_inj) (fun s => (p (idx s)).qs.complete _)
  have f := z.right.comp (h.right.right.right.left.pull idx)
  have hl := slot f r.right.left (fun j => (p j.1).a_le _)
  have hr' := slot f r.right.right.left (fun j => (p j.1).b_le _)
  exact hr.tabulate _ (w.pair (r.right.right.right.pair (hl.pair hr')))

theorem groups_pt (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => weights (p i) (μ i))) :
    PT R x (fun i => groups (p i) (μ i)) := by
  let cs := fun i => (p i).cs.data
  let idx := fun j : StepIndex cs => j.1
  have t := h
  unfold data coords at t
  have rows := t.right.right.right.right.left
  have z := rows.localInput
  exact rows.tabulate _ (row_group (c := record cs)
    (z.right.comp (h.pull idx)) (z.right.comp (hw.pull idx)) z.left)

theorem book_pt (h : PT R x (fun i => data (p i)))
    (ht : PT R x (fun i => Generate.output (p i).qs.data (p i).cs.data
      (List.range (n i+1)) (T i))) : PT R x (fun i => book (p i) (T i)) := by
  have hu := upto_pt h
  unfold data Signed.graph at h
  have hp := prepareAll (W := fun i => (p i).Z) (ε := fun i => (p i).ε)
    hu h.right.right.right.right.left
  exact h.left.left.pair (h.right.left.pair (h.right.right.left.cutResolution.pair (hp.pair ht)))

theorem epsilon (h : PT R x (fun i => data (p i))) : PT R x (fun i => ratField (p i).ε) := by
  unfold data at h
  exact h.right.right.left

theorem queries [∀ i, Fintype (I i)] (h : PT R x (fun i => data (p i))) :
    PT R x (fun i => field (Fintype.card (I i))) := by
  unfold data at h
  exact h.right.left.size.countNat.eq (fun i => by rw [(Signed.ordered (p i).qs).length])

variable [∀ i, Fintype (C i)]

theorem dimension (h : PT R x (fun i => data (p i))) :
    PT R x (fun i => field (Fintype.card (C i))) := by
  unfold data Signed.graph at h
  exact h.left.left.size.countNat.eq (fun i => by rw [(Signed.ordered (p i).cs).length])

theorem bound [∀ i, Nonempty (C i)] (hs : Bound R (fun i => states (p i) (B i))) :
    Bound R (fun i => 2^(B i)) :=
  hs.mono fun _ =>
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_self_pow Fintype.card_pos.ne' _)

end IntervalSums.Machine.VectorLP
