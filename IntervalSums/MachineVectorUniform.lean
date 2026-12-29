/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorDecode
public import IntervalSums.MachineVectorTrace
public import IntervalSums.MachineVectorBudgetPT
public import IntervalSums.MachineVectorSparse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing the formulation that enforces every counter test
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

def exactRows := Records.pairs p.u (height p.u) (2^resolution p.ε)
def uniformTable := exactTable p (exactRows p)
def U := uniformWidth p.u p.ε

theorem uniform_length (c : C) (j : ℕ) :
    (uniformTable p c j).length = 2^U p := by
  rw [uniformTable,exactTable,List.length_map,exactRows,Records.length]
  rfl

def maximum [Fintype I] [Fintype C] := program p (U p) (uniformTable p) (fun _ => 1) 0
end

theorem unit_weights (h : PT R x (fun i => data (p i))) :
    PT R x (fun i => weights (p i) (fun _ => 1)) := by
  unfold data at h
  exact h.right.left.tabulate _ (PT.const h.right.left.localInput.input (ratField 1))

theorem cap_bound (u : ℕ) (ε : ℚ) : 2^resolution ε ≤ 2^uniformWidth u ε := by
  apply Nat.le_trans _ Nat.lt_two_pow_self.le
  unfold uniformWidth CutUniform.bits height
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (le_trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

variable [∀ i, Fintype (I i)]

theorem coord_pt {c : (i : ι) → C i}
    (h : PT R x (fun i => data (p i)))
    (hr : PT R x (fun i => row (p i) (fun _ => 1) (c i)))
    (hb : Bound R (fun i => 2^(U (p i)))) :
    PT R x (fun i => Tables.listBits (p i).qs.data (uniformTable (p i) (c i) 0)) := by
  have hu := upto_pt h
  have he := epsilon h
  have hk := hb.mono (g := fun i => 2^resolution (p i).ε)
    (fun i => cap_bound _ _)
  have hc := Records.pt hu hu.tickDigits (he.cutResolution.powTwo.ticksNat hk)
    (fun _ => by positivity) hb
  have qa := Generate.prepare (l := fun i => (p i).qs.data)
    (ω := fun _ _ => 1)
    (s := fun i => (p i).Z.scale (c i))
    (a := fun i => (p i).X.g ∘ (p i).Z.a)
    (b := fun i => (p i).X.g ∘ (p i).Z.b)
    (fun i => Signed.ordered (p i).qs) hr hu he hk
  exact Records.table_pt hc hu qa (fun _ _ => Generate.level_le _ _)

theorem exact_book (h : PT R x (fun i => data (p i)))
    (hb : Bound R (fun i => 2^(U (p i)))) :
    PT R x (fun i => book (p i) (uniformTable (p i))) := by
  let cs := fun i => (p i).cs.data
  let idx := fun v : StepIndex cs => v.1
  have a := groups_pt h (unit_weights h)
  unfold groups at a
  have z := a.localInput
  have u := coord_pt (c := record cs) (z.right.comp (h.pull idx)) z.left (hb.pull idx)
  have w := h
  unfold data at w
  have cuts := z.right.comp ((slotValues w.right.right.right.left).pull idx)
  let positions := fun v : StepIndex cs => List.range (n v.1+1)
  have v := cuts.tabulate (fun s j => Tables.listBits (p (idx s)).qs.data
    (uniformTable (p (idx s)) (record cs s) j))
    (cuts.localInput.right.comp (u.pull (fun t : StepIndex positions => t.1)))
  exact book_pt h (a.tabulate _ v)

variable [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]

theorem uniform_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hs : Bound R (fun i => states (p i) (U (p i)))) :
    PT R x (fun i => (maximum (p i)).encode) :=
  graph_pt he h (uniformPT (upto_pt h) (epsilon h)) hs (fun i => uniform_length (p i))
    (exact_book h (bound hs)) (unit_weights h) (PT.const h.input (ratField 0))

end IntervalSums.Machine.VectorLP
