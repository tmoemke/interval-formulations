/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFoldPT
public import IntervalSums.CutLocal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Names of counter states and expanded edges

The exact prefix uses a binary field. The list index counts records,
so its unary representation costs at most the length of the list.
-/
namespace IntervalSums.Machine.Path.Counter
open CutLocal

variable {V G C : Type} {N B : Nat}

def stateName (cs : List C) (v : State C N B) :=
  table (fun c => Frame.encode (field (v c).1.val) (ticks (v c).2.val)) cs

def nodeName (label : V → Tape) (cs : List C) (u : V × State C N B) :=
  Frame.encode (label u.1) (stateName cs u.2)

def edgeName (baseName : G → Tape) (cs : List C) (e : Edge G C N B) :=
  Frame.encode (baseName e.1) (Frame.encode (stateName cs e.2.1) (stateName cs e.2.2))

end IntervalSums.Machine.Path.Counter
