/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDepRows
public import IntervalSums.EnumerateTuples

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Encodings for compact labels, states and local rule candidates -/

namespace IntervalSums.Machine.Catalog
open Packets Protocol Enumerate
variable {n H D m k i C s : Nat} {S A : Type}

def sorted (v : ListCode.Lists s C) := vec (fun _ => fin) v.val
def strand (v : (Fin k → Row m k 0) × (∀ i : Fin (m-k/2+1), Row m k i)) :=
  pairKey (vec (fun _ => sorted)) (vec (fun _ => sorted)) v
def family (v : Family m) := vec (fun _ => strand) v
def contents (v : Contents m) := vec (fun _ => vec (fun _ => family)) v
def header (v : Header n) := opt (pairKey fin (fun b => [b])) v
def headers (v : Headers n m) := vec (fun _ => vec (fun _ => header)) v
def tag (v : Protocol.Tag n m) := pairKey contents (pairKey headers fin) v
def gap (v : Ordinary.Gap D H) := field v.val
def state (e : S → Tape) (v : Ordinary.State n H D S) :=
  pairKey fin (pairKey fin (pairKey fin (pairKey e (pairKey e (pairKey gap gap))))) v.code
def action (f : A → Tape) : Ordinary.Move n A → Tape
  | .stop => [false]
  | .left => [true,false]
  | .right => [true,true,false]
  | .take j a => true :: true :: true :: Frame.encode (fin j) (f a)
def branch (e : S → Tape) (v : Flow.Branch S) := opt (pairKey e (opt e)) (Ordinary.branchCode v)
def base (e : S → Tape) (f : A → Tape)
    (v : Ordinary.State n H D S × Ordinary.Move n A × Flow.Branch (Ordinary.State n H D S)) :=
  pairKey (state e) (pairKey (action f) (branch (state e))) v
def source (e : S → Tape) (v : Decorated.State n H D S (Protocol.Tag n m)) :=
  pairKey (state e) (opt tag) v
def candidate (e : S → Tape) (f : A → Tape) (v : Candidate n H D m S A) :=
  pairKey (base e f) (pairKey (opt tag) (pairKey (opt tag) (opt tag))) v

end IntervalSums.Machine.Catalog
