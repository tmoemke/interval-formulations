/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineForestStorage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Computing a tree record from its two children -/
namespace IntervalSums.Machine.Physical.Forest
open Anchor Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Words.Dimensions
variable {ι : Type} {R n N : ι → ℕ} {x : ι → Machine.Tape} {l r : ι → Shape}

theorem leaf_code (hN : PT R x (fun i => ticks (N i))) (hn : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => code (N i) (.leaf (n i))) := by
  have prof := hN.writeVec (fun _ _ => ticks) (fun _ _ => 0) (fun _ _ _ hy _ => PT.const hy.input _)
  have tail : PT R x (fun i => table id (List.replicate (n i) ([] : Machine.Tape))) := by
    exact hn.eq (fun i => by rw [ticks_table]; simp [table])
  have sz := tick_add hn (b := fun _ => 2) (PT.const hn.input _)
  simp only [code,size,Shape.nodes,Shape.marks,Shape.paths,mul_zero,zero_add]
  exact sz.pair (hn.pair (prof.pair tail))

theorem fork_profile (hN : PT R x (fun i => ticks (N i)))
    (hl : PT R x (fun i => profile (N i) (l i))) (hr : PT R x (fun i => profile (N i) (r i))) :
    PT R x (fun i => profile (N i) (.fork (l i) (r i))) := by
  unfold profile vec at hl hr
  apply hN.writeVec
  intro κ ix j y hy hj
  let k := fun i => (⟨(j i).val - 1,(Nat.sub_le _ _).trans_lt (j i).isLt⟩ : Fin (N (ix i)))
  have hk : PT (R ∘ ix) y (fun i => ticks (k i).val) :=
    Words.Threshold.tick_sub hj (b := fun _ => 1) (PT.const hj.input _)
  have a := (hy.comp (hl.pull ix)).ordPos (j := k) hk
  have b := (hy.comp (hr.pull ix)).ordPos (j := k) hk
  have z := hj.same (PT.const hy.input (ticks 0))
  apply (z.ite (PT.const hy.input (ticks 1)) (tick_add a b)).eq
  intro i
  simp only [k]
  cases (j i).val <;> simp [Shape.level,ticks,List.replicate_succ]

theorem attach {p : ι → List (List Bool)} (b : Bool) (hp : PT R x (fun i => table id (p i))) :
    PT R x (fun i => table id ((p i).map (b :: ·))) :=
  hp.mapRows (fun _ => (b :: ·))
    ((PT.const hp.localInput.input [b]).append hp.localInput.left)

theorem fork_paths (hl : PT R x (fun i => table id (l i).paths))
    (hr : PT R x (fun i => table id (r i).paths)) :
    PT R x (fun i => table id (forestPaths (l i) (r i))) :=
  ((attach false hl).append (attach true hr)).eq (fun _ => (table_append ..).symm)

theorem fork_code (hN : PT R x (fun i => ticks (N i)))
    (hl : PT R x (fun i => code (N i) (l i))) (hr : PT R x (fun i => code (N i) (r i))) :
    PT R x (fun i => code (N i) (.fork (l i) (r i))) := by
  have h := tick_add (tick_add hl.left hr.left) (b := fun _ => 1) (PT.const hl.input _)
  have he : PT R x (fun i => ticks (size (.fork (l i) (r i)))) :=
    h.eq (by intro i; apply congrArg ticks; simp only [size,Shape.nodes,Shape.marks]; omega)
  exact he.pair ((tick_add hl.right.left hr.right.left).pair
    ((fork_profile hN hl.right.right.left hr.right.right.left).pair
      (fork_paths hl.right.right.right hr.right.right.right)))

end
end IntervalSums.Machine.Physical.Forest
