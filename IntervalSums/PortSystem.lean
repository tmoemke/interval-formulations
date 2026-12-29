/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAssembly

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An enlargement with one annotation at each port

A tuple stores a private record and a separate annotation at each
incident state. A child only sees its own annotation. The height is
unchanged. Only tuples with positive mass will be used in a sampled
tree, so we can take a full product as the ambient type.
-/
namespace IntervalSums.Flow.System.Ports
open Classical
noncomputable section

variable {U V D M : Type} (G : System U V)

abbrev Tuple (V D M : Type) := V × D × D × D × M

def make (v : V) (tag : Port → D) (privateData : M) : Tuple V D M :=
  (v,tag .source,tag .left,tag .right,privateData)

def attach (l r : D) : Branch U → Branch (U × D)
  | .leaf => .leaf
  | .unary u => .unary (u,l)
  | .split u v => .split (u,l) (v,r)

def system (D M : Type) : System (U × D) (Tuple V D M) where
  src t := (G.src t.1,t.2.1)
  kids t := attach t.2.2.1 t.2.2.2.1 (G.kids t.1)
  root s := G.root s.1
  height s := G.height s.1
  down t u h := by
    apply G.down t.1
    cases he : G.kids t.1 <;> rw [he] at h
    · exact h.elim
    · exact congrArg Prod.fst h
    · exact Or.imp (congrArg Prod.fst) (congrArg Prod.fst) h

def erase (D M : Type) : Projection (system G D M) G where
  state := Prod.fst
  tuple := Prod.fst
  src _ := rfl
  kids t := by
    change G.kids t.1 = (attach _ _ (G.kids t.1)).map Prod.fst
    cases G.kids t.1 <;> rfl
  root _ h := h

theorem at_port (v : V) (tag : Port → D) (x : M) (i : Port) :
    (system G D M).port (make v tag x) i =
      (G.port v i).map (fun u => (u,tag i)) := by
  cases i <;> simp only [port,make,system] <;> cases G.kids v <;> rfl

theorem present {v : V} {i : Port} {u : U} (hu : G.port v i = some u)
    (tag : Port → D) (x : M) :
    (system G D M).port (make v tag x) i = some (u,tag i) := by
  rw [at_port,hu]
  rfl

end
end IntervalSums.Flow.System.Ports
