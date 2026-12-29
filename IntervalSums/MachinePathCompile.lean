/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathSolve
public import IntervalSums.MachineAddressPT
public import IntervalSums.MachineRatPTTicks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling one adjacency layer from an edge list

Each edge has a name, two vertex names, an availability bit and a
rational weight. The compiler scans that list to locate the two table
positions used by an edge. A predecessor row contains exactly the
available edges whose source agrees with the previous destination.
The initial row applies only the availability test.
-/

namespace IntervalSums.Machine.Path.Compile
open Enumerate (Input)

structure Stage (V G : Type) where
  src : G → V
  dst : G → V
  node : V → Tape
  edge : G → Tape
  node_inj : Function.Injective node
  edge_inj : Function.Injective edge
  order : Input G
  allow : G → Bool
  reward : G → Rat

namespace Stage
variable {V G : Type} (a : Stage V G)

def entry (e : G) := Frame.encode (a.edge e) (Frame.encode (a.node (a.src e))
  (Frame.encode (a.node (a.dst e)) (Frame.encode [a.allow e] (ratField (a.reward e)))))
def input := table a.entry a.order.data

variable [DecidableEq G] [DecidableEq V]

def rows (p : List (Option G)) := p.map (DP.choices a.src a.dst a.order a.allow)
def code (p : List (Option G)) :=
  Layer.instructions a.order a.reward (a.rows p)
def initial := a.code [none]
def normal := a.code (a.order.data.map some)
def raw (e : G) :=
  Script.bits (Layer.order a.order) (Layer.command a.order a.reward e)

def take (p : Option G) (e : G) :=
  if a.allow e && DP.follows a.src a.dst p e then a.raw e else []
def block (p : Option G) := Script.bits (Layer.order a.order)
  (Layer.block a.order a.reward (DP.choices a.src a.dst a.order a.allow p))

omit [DecidableEq V] in
theorem positions [BEq (G × Bool)] [LawfulBEq (G × Bool)] (e : G) (b : Bool) :
    (Layer.order a.order).data.idxOf (e,b) = 2*a.order.data.idxOf e + b.toNat := by
  have he := a.order.complete e
  unfold Layer.order
  dsimp only
  generalize a.order.data = xs at *
  induction xs with
  | nil => contradiction
  | cons g xs ih =>
    rw [show (g::xs) ×ˢ [false,true] = (g,false)::(g,true)::(xs ×ˢ [false,true]) from rfl]
    by_cases h : e = g
    · subst g
      cases b <;> simp
    · have h₁ : ((g,false) == (e,b)) = false := by simp [Ne.symm h]
      have h₂ : ((g,true) == (e,b)) = false := by simp [Ne.symm h]
      have h₃ : (g == e) = false := by simp [Ne.symm h]
      specialize ih ((List.mem_cons.mp he).resolve_left h)
      rw [List.idxOf_cons,List.idxOf_cons,List.idxOf_cons,h₁,h₂,h₃]
      simp
      omega

def fetch (k : Nat) : Tape := true :: unary k

omit [DecidableEq V] in
theorem raw_eq (e : G) :
    let i := a.order.data.idxOf e
    let d := Tag.encode (ratField (a.reward e))
    let k := fetch (2*i)
    let v := fetch (2*i+1)
    a.raw e = Tag.encode [true] ++ k ++ d ++ v ++ k ++
      Tag.encode (ratField (a.order.data.length+1 : Nat)) ++
      Tag.encode (ratField (i : Rat)) ++ d ++ v := by
  simp only [raw,Layer.command,Script.bits,List.map_append,List.flatMap_append,List.map_cons,
    List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,Script.emit,List.map_map,
    Script.command,Gather.code,List.flatMap_map,fetch]
  letI : BEq (G × Bool) := instBEqOfDecidableEq
  rw [positions a e false,positions a e true]
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  rfl

theorem block_eq (p : Option G) : a.block p =
    Tag.encode (Path.record none) ++ a.order.data.flatMap (a.take p) ++ Tag.encode [false] := by
  have he (es : List G) :
      Script.bits (Layer.order a.order)
        ((es.filter fun e => a.allow e && DP.follows a.src a.dst p e).flatMap
          (Layer.command a.order a.reward)) = es.flatMap (a.take p) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.filter_cons,List.flatMap_cons,take]
      split
      · rw [List.flatMap_cons,Script.bits,List.map_append,List.flatMap_append,← ih]
        rfl
      · exact ih
  rw [block,Layer.block,DP.choices,Script.bits,List.map_append,List.map_append,
    List.flatMap_append,List.flatMap_append,← he]
  rfl

end Stage

end IntervalSums.Machine.Path.Compile
