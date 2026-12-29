/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathCompile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform compilation of transition tests and table addresses
-/
namespace IntervalSums.Machine.Path.Compile
open Stage

variable {ι : Type} {R : ι → Nat} {x : ι → Tape}
  {V G : ι → Type} [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (V i)]
  {a : (i : ι) → Stage (V i) (G i)}

def items (a : (i : ι) → Stage (V i) (G i)) (i : ι) := (a i).order.data

def row {a : (i : ι) → Stage (V i) (G i)} (j : StepIndex (items a)) :=
  Machine.record (items a) j

omit [∀ i, DecidableEq (V i)] in
theorem raw_pt {e : (i : ι) → G i}
    (h : PT R x (fun i => (a i).input)) (g : PT R x (fun i => (a i).entry (e i))) :
    PT R x (fun i => (a i).raw (e i)) := by
  unfold Stage.input at h
  unfold Stage.entry at g
  have names := h.tabulate (fun i => (a i).edge) (by
    have hu := h.localInput.left
    unfold Stage.entry at hu
    exact hu.left)
  unfold table at names
  have idx : PT R x (fun i => ticks ((a i).order.data.idxOf (e i))) :=
    (names.index g.left).eq (fun i => by
      rw [idxOf_encode _ (fun _ _ h => (a i).edge_inj h)])
  have hk : PT R x (fun i => ticks (2*(a i).order.data.idxOf (e i))) :=
    (idx.append idx).eq (fun i => by rw [ticks_append,two_mul])
  have hv : PT R x (fun i => ticks (2*(a i).order.data.idxOf (e i)+1)) :=
    (hk.append (PT.const h.input (ticks 1))).eq (fun i => ticks_append _ _)
  have hc : PT R x (fun i => ticks ((a i).order.data.length+1)) :=
    (h.size.append (PT.const h.input (ticks 1))).eq (fun i => ticks_append _ _)
  have k := (PT.const h.input [true]).append hk.toUnary
  have v := (PT.const h.input [true]).append hv.toUnary
  have d := g.right.right.right.right.tag
  have head := (((PT.const h.input (Tag.encode [true])).append k).append d).append v
  have mid := ((head.append k).append hc.countNat.natRat.tag).append idx.countNat.natRat.tag
  exact ((mid.append d).append v).eq (fun i => ((a i).raw_eq (e i)).symm)

theorem block_pt {p : (i : ι) → Option (G i)}
    (h : PT R x (fun i => (a i).input))
    (hf : PT (fun j : StepIndex (items a) => R j.1)
      (fun j => Frame.encode ((a j.1).entry (row j)) (x j.1))
      (fun j => [DP.follows (a j.1).src (a j.1).dst (p j.1) (row j)])) :
    PT R x (fun i => (a i).block (p i)) := by
  have m : PT R x (fun i => table (a i).entry (items a i)) := h
  have g := m.localInput
  have y := g.right.comp (h.pull (fun j : StepIndex (items a) => j.1))
  have raw := raw_pt y g.left
  have ok := g.left
  unfold Stage.entry at ok
  have allow := ok.right.right.right.left
  have empty := PT.const g.input []
  have body := allow.ite (hf.ite raw empty) empty
  have hu := m.collect (fun i => (a i).take (p i)) (body.eq (fun j => by
    unfold Stage.take
    unfold row
    cases he : (a j.1).allow (Machine.record (items a) j) <;> simp [he]))
  exact (((PT.const h.input (Tag.encode (Path.record none))).append hu).append
    (PT.const h.input (Tag.encode [false]))).eq (fun i => ((a i).block_eq _).symm)

theorem code_eq {i : ι} (s : Stage (V i) (G i)) (ps : List (Option (G i))) :
    s.code ps = Frame.encode (ps.flatMap s.block) [] := by
  unfold Stage.code Layer.instructions Script.preamble Layer.code Stage.rows Stage.block
  simp only [Script.bits,List.map_flatMap,List.flatMap_assoc,List.flatMap_map]

theorem initial_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => (a i).initial) := by
  have hp := block_pt (p := fun _ => none) h (PT.const
    (show PT R x (fun i => table (a i).entry (items a i)) from h).localInput.input [true])
  apply (hp.pair (PT.const h.input [])).eq
  intro i
  rw [Stage.initial,code_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem normal_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => (a i).normal) := by
  have m : PT R x (fun i => table (a i).entry (items a i)) := h
  have g := m.localInput
  have y := g.right.comp (h.pull (fun j : StepIndex (items a) => j.1))
  have row_pt := block_pt (a := fun j : StepIndex (items a) => a j.1)
    (p := fun j => some (row j)) y (by
      have l := y
      unfold Stage.input at l
      have z := l.localInput
      have hd := z.right.left
      have hs := z.left
      unfold Stage.entry at hd hs
      apply (hd.right.right.left.same hs.right.left).eq
      intro j
      rw [DP.follows]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq,decide_eq_true_iff]
      exact (a j.1.1).node_inj.eq_iff)
  have hc := m.collect (fun i e => (a i).block (some e)) row_pt
  apply (hc.pair (PT.const h.input [])).eq
  intro i
  rw [Stage.normal,code_eq,List.flatMap_map]
  rfl

end IntervalSums.Machine.Path.Compile
