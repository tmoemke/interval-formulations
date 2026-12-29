/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderEncode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A concrete input for a grammar and a family of readers
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram

variable {S T C D : Type} [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]

def stamp (i : Signed.Fields C D) (q : Q i) :=
  Frame.encode (number ks i) (number (qs i) q)

def state (i : Signed.Fields C D) :=
  encodeVertex ts (qs i) (stamp qs ks i) (A i)

def toReader (i : Signed.Fields C D) : Reader :=
  (qs i).data.map (state A ts qs ks i)

def toRule (t : T) : Rule :=
  let s := number ss (G.src t)
  let r := number ts t
  match G.kids t with
  | .leaf => ⟨r,s,none,none⟩
  | .unary i => ⟨r,s,none,some (number ss i)⟩
  | .split i j => ⟨r,s,some (number ss i),some (number ss j)⟩

def toNode (s : S) : Node := (number ss s,decide (G.root s))

def data : Book where
  nodes := ss.data.map (toNode G ss)
  rules := ts.data.map (toRule G ts ss)
  readers := ks.data.map (toReader A ts qs ks)

def pairOrder (i j : Signed.Fields C D) := prodOrder (qs i) (qs j)
def order : Input (AllGram.Index S Q) :=
  sigmaOrder ks fun i => sigmaOrder ks fun j => prodOrder ss (pairOrder qs i j)

def ref : AllGram.Index S Q → Tape
  | ⟨i,j,s,q,r⟩ => Frame.encode (number ss s) (Frame.encode (stamp qs ks i q) (stamp qs ks j r))

theorem stamp_inj (i : Signed.Fields C D) : Function.Injective (stamp qs ks i) :=
  fun _ _ h => number_inj _ (frame_inj h).2

theorem ref_inj : Function.Injective (ref ss qs ks) := by
  rintro ⟨i,j,s,a,b⟩ ⟨i',j',s',a',b'⟩ h
  obtain ⟨hs,h⟩ := frame_inj h
  obtain ⟨ha,hb⟩ := frame_inj h
  have ei : i = i' := number_inj ks (frame_inj ha).1
  have ej : j = j' := number_inj ks (frame_inj hb).1
  subst i' j'
  have ea := stamp_inj qs ks i ha
  have eb := stamp_inj qs ks j hb
  have es := number_inj ss hs
  subst a' b' s'
  rfl

def matched (i j : Signed.Fields C D) (p : Q i × Q j) : Pair :=
  (state A ts qs ks i p.1,state A ts qs ks j p.2)

def members (i j : Signed.Fields C D) :=
  (toReader A ts qs ks i,toReader A ts qs ks j)

def tagged (i j : Signed.Fields C D) (p : S × Q i × Q j) : Index :=
  (toNode G ss p.1,matched A ts qs ks i j p.2)

theorem product_map {α β γ δ : Type} (x : List α) (y : List β) (f : α → γ) (g : β → δ) :
    (x.map f ×ˢ y.map g) = (x ×ˢ y).map (fun p => (f p.1,g p.2)) := by
  change List.product _ _ = List.map _ (List.product _ _)
  simp only [List.product,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem pairs_eq (i j : Signed.Fields C D) :
    pairs (members A ts qs ks i j) =
      (pairOrder qs i j).data.map (matched A ts qs ks i j) :=
  product_map _ _ _ _

theorem indices_eq (i j : Signed.Fields C D) :
    indices (data G A ts ss qs ks).nodes (members A ts qs ks i j) =
      (prodOrder ss (pairOrder qs i j)).data.map (tagged G A ts ss qs ks i j) := by
  rw [indices,pairs_eq]
  exact product_map _ _ _ _

theorem groups_eq :
    allGroups (data G A ts ss qs ks) =
      (ks.data ×ˢ ks.data).map (fun p => members A ts qs ks p.1 p.2) :=
  product_map _ _ _ _

end IntervalSums.Machine.ReaderData
