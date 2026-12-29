/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePicks
public import IntervalSums.GramRationalGate
public import IntervalSums.MachineDistinctRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Following a finite path in a dyadic grid -/
namespace IntervalSums.Machine.Single.Cells
open Anchor.Subdivision.Slice.Rational Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R f a d j k : ι → ℕ} {x : ι → Tape}
    {p : ι → List Bool} {v g y : ι → ℚ} {c : ι → Cell} {s t : ι → Finset ℕ}

def step (h : ℕ) (b : Bool) := h+h+b.toNat
def index (p : List Bool) := p.foldl step 0

theorem index_snoc (p : List Bool) (b : Bool) :
    index (p ++ [b]) = step (index p) b := by simp [index]

theorem index_lt (p : List Bool) : index p < 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p b ih =>
    rw [index_snoc,List.length_append,List.length_singleton,pow_succ]
    cases b <;> simp only [step,Bool.toNat_true,Bool.toNat_false] <;> omega

theorem step_pt {b : ι → Bool} (hd : PT R x (fun i => ticks (d i)))
    (hb : PT R x (fun i => [b i])) : PT R x (fun i => ticks (step (d i) (b i))) := by
  have t := (hb.ite (PT.const hb.input (ticks 1)) (PT.const hb.input (ticks 0))).eq
    (z := fun i => ticks (b i).toNat) (by intro i; cases b i <;> rfl)
  exact tick_add (tick_add hd hd) t

theorem index_pt (hp : PT R x (fun i => table (fun b => [b]) (p i)))
    (hb : Bound R (fun i => 2^(p i).length)) :
    PT R x (fun i => ticks (index (p i))) := by
  let ix := fun j : StepIndex p => j.1
  let state := fun i k => ticks (index ((p i).take k))
  have hs : Short (R ∘ ix) (fun j => state (ix j) j.2.val) := by
    refine (hb.pull ix).mono ?_
    intro j
    unfold state
    rw [length_ticks]
    exact (index_lt _).le.trans (Nat.pow_le_pow_right (by decide)
      (by rw [List.length_take]; exact Nat.min_le_right _ _))
  have v := PT.id (hp.localInput.left.output.pair hs)
  have st := step_pt (d := fun j => index ((p (ix j)).take j.2.val)) v.right v.left
  exact (hp.fold state (PT.const hp.input (ticks 0)) (st.eq (by
    intro j
    simp only [state,ix,record,List.take_succ_eq_append_getElem j.2.isLt,index_snoc]))).eq
      (by intro i; simp [state])

theorem snoc (p : List Bool) (b : Bool) (c : Cell) :
    follow c (p ++ [b]) = half (follow c p) b := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih => exact ih _

theorem width_eq (p : List Bool) (c : Cell) :
    (follow c p).width = c.width / 2^p.length := by
  induction p using List.reverseRecOn with
  | nil => simp [follow]
  | append_singleton p b ih =>
    rw [snoc,List.length_append,List.length_singleton,pow_succ,div_mul_eq_div_div]
    exact congrArg (· / 2) ih

theorem lo_eq (p : List Bool) (c : Cell) :
    (follow c p).lo = c.lo + index p * (follow c p).width := by
  induction p using List.reverseRecOn with
  | nil => simp [index,follow]
  | append_singleton p b ih =>
    rw [snoc,index_snoc]
    cases b <;> simp [step,half,ih] <;> ring

def code (c : Cell) := Frame.encode (ratField c.lo) (ratField c.width)

theorem follow_pt (hc : PT R x (fun i => code (c i)))
    (hp : PT R x (fun i => table (fun b => [b]) (p i)))
    (hb : Bound R (fun i => 2^(p i).length)) :
    PT R x (fun i => code (follow (c i) (p i))) := by
  unfold code at *
  have width := (hc.right.divRat ((PT.const hp.input (ratField 2)).powRat hp.size)).eq
    (z := fun i => ratField (follow (c i) (p i)).width)
    (fun i => congrArg ratField (width_eq _ _).symm)
  exact ((hc.left.addRat ((index_pt hp hb).countNat.natRat.mulRat width)).pair width).eq
    (fun i => by rw [← lo_eq])

end IntervalSums.Machine.Single.Cells
