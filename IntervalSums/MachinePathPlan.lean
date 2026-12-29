/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathStagePT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the whole signed layered graph

Each layer contains the same ordered list of edges, with its own
availability bits and rational rewards. The input gives layer zero
first, followed by the remaining layers in backward order.
-/
namespace IntervalSums.Machine.Path.Compile
open Enumerate (Input)

structure Plan (V G : Type) (n : Nat) where
  src : G → V
  dst : G → V
  node : V → Tape
  edge : G → Tape
  node_inj : Function.Injective node
  edge_inj : Function.Injective edge
  order : Input G
  allow : Fin (n+1) → G → Bool
  reward : Fin (n+1) → G → Rat

namespace Plan
variable {V G : Type} {n : Nat} (a : Plan V G n)

def stage (j : Fin (n+1)) : Stage V G :=
  ⟨a.src,a.dst,a.node,a.edge,a.node_inj,a.edge_inj,a.order,a.allow j,a.reward j⟩

def rest := (List.ofFn fun j : Fin n => a.stage j.succ).reverse
def input := Frame.encode (a.stage 0).input (table Stage.input a.rest)

theorem rest_length : a.rest.length = n := by simp [rest]

theorem width_bound (j : Fin (n+1)) (e : G) : Dot.width (a.reward j e) ≤ a.input.length := by
  have hh : (a.stage j).input.length ≤ a.input.length := by
    rw [input,Frame.length_encode]
    cases j using Fin.cases with
    | zero => omega
    | succ i =>
      have := entry_length Stage.input (show a.stage i.succ ∈ a.rest from
        List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
      omega
  have hu := entry_length (a.stage j).entry (a.order.complete e)
  rw [Stage.input] at hh
  have he := hu.trans hh
  simp only [Stage.entry,stage,Frame.length_encode] at he
  have := Dot.encoded_lower (a.reward j e)
  omega

variable [DecidableEq G] [DecidableEq V]

def compiled := Solve.input a.src a.dst a.order a.allow a.reward

theorem suffix_eq {k : Nat} (r : Fin k → Fin (n+1)) (ys : Tape) :
    DP.commands a.src a.dst a.order k (fun j => a.allow (r j))
      (fun j => a.reward (r j)) (a.order.data.map some) ys =
    table (fun b : Stage V G => b.normal.reverse) (List.ofFn fun j => a.stage (r j)).reverse ++ ys := by
  induction k generalizing ys with
  | zero => rw [DP.commands,List.ofFn_zero];rfl
  | succ k ih =>
    rw [DP.commands,Schedule.push,ih (fun j => r j.succ),List.ofFn_succ,List.reverse_cons,
      table_append,List.append_assoc,table_cons,table_nil,frame_append,List.nil_append]
    rfl

theorem stream_eq :
    DP.commands a.src a.dst a.order (n+1) a.allow a.reward [none] [] =
      table (fun b : Stage V G => b.normal.reverse) a.rest ++
        Frame.encode (a.stage 0).initial.reverse [] := by
  rw [DP.commands,Schedule.push,a.suffix_eq Fin.succ]
  rfl

end Plan

theorem digits_eq (b n : Nat) :
    Digits.commands b n =
      (List.replicate n (true :: field b)).flatten ++ [false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Digits.commands,List.replicate_succ,List.flatten_cons,List.append_assoc,ih]
    rfl

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
  {V G : ι → Type} [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (V i)]
  {a : (i : ι) → Plan (V i) (G i) (n i)}

omit [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (V i)] in
theorem start_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => DP.initial (a i).order (n i+1) [none]) := by
  have he := h
  unfold Plan.input at he
  have hz := he.left
  unfold Stage.input at hz
  have ht := hz.forEach (PT.const h.input (Path.record (some (0,0))))
  apply ht.eq
  intro i
  rw [DP.initial,Layer.table,entries,List.flatMap_map]
  rfl

omit [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (V i)] in
theorem radix_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => Digits.commands ((a i).order.data.length+1) (n i+1)) := by
  unfold Plan.input at h
  have hu := h.left
  unfold Stage.input at hu
  have hb : PT R x (fun i => ticks ((a i).order.data.length+1)) :=
    (hu.size.append (PT.const h.input (ticks 1))).eq (fun i => ticks_append _ _)
  have hn : PT R x (fun i => ticks (n i+1)) := by
    apply (h.right.size.append (PT.const h.input (ticks 1))).eq
    intro i
    rw [ticks_append,Plan.rest_length]
  have entry := (PT.const h.input [true]).append hb.countNat
  exact ((hn.repeatBits entry).append (PT.const h.input [false])).eq (fun _ => (digits_eq _ _).symm)

theorem schedule_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => DP.commands (a i).src (a i).dst (a i).order (n i+1)
      (a i).allow (a i).reward [none] []) := by
  unfold Plan.input at h
  have hs := h.right.tabulate (fun _ b => b.normal.reverse)
    (normal_pt h.right.localInput.left).reverse
  have hi := (initial_pt h.left).reverse.pair (PT.const h.input [])
  exact (hs.append hi).eq (fun i => (Plan.stream_eq _).symm)

theorem compile_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => (a i).compiled) :=
  ((start_pt h).pair (schedule_pt h)).pair (radix_pt h)

end IntervalSums.Machine.Path.Compile
