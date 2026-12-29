/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Each generated row has exactly the required coefficients and children
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram
open AllGram (place)

variable {S T C D : Type} [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]
    (i j : Signed.Fields C D)

theorem read_leaf (t : T) (q : Q i) :
    find (state A ts qs ks i q) (key (number ts t) none none) = (A i).leaf t q :=
  read_entry ts (qs i) _ (stamp_inj qs ks i) (A i) q (t,none,none)

theorem read_one (t : T) (q a : Q i) :
    find (state A ts qs ks i q) (key (number ts t) none (some (stamp qs ks i a))) =
      (A i).unary t q a :=
  read_entry ts (qs i) _ (stamp_inj qs ks i) (A i) q (t,none,some a)

theorem read_two (t : T) (q a b : Q i) :
    find (state A ts qs ks i q)
      (key (number ts t) (some (stamp qs ks i a)) (some (stamp qs ks i b))) =
      (A i).split t q a b :=
  read_entry ts (qs i) _ (stamp_inj qs ks i) (A i) q (t,some a,some b)

theorem id_state (q : Q i) : (state A ts qs ks i q).id = stamp qs ks i q := rfl

omit [DecidablePred G.root] in
theorem terms_eq (p : Q i × Q j) (t : T) :
    terms (pairs (members A ts qs ks i j)) (matched A ts qs ks i j p) (toRule G ts ss t) =
      (Named.factors G (A i) (A j) (place i j) (pairOrder qs i j) p t).map
        (Named.name (ref ss qs ks)) := by
  rw [pairs_eq,toRule,Named.factors]
  cases G.kids t <;>
    simp only [terms,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,if_false,if_true,
      List.map_cons,List.map_nil,List.map_map,Function.comp_def,product_map,
      leaf,one,two,weights,matched,cellKey,Option.map_none,Option.map_some,
      id_state,read_leaf,read_one,read_two,Named.name,Option.getD_some,name,place,ref]
  simp only [show ∀ l : List (Q i × Q j), l ×ˢ l = List.product l l from fun _ => rfl,
    List.product,List.map_flatMap,List.map_map,Function.comp_def,Named.name,Option.map_some,ref]

theorem generate_eq (p : S × Q i × Q j) :
    generate (data G A ts ss qs ks).rules (pairs (members A ts qs ks i j))
      (tagged G A ts ss qs ks i j p) =
      (Named.update G A ts (pairOrder qs) (place i j p)).map
        (Named.name (ref ss qs ks)) := by
  obtain ⟨s,q⟩ := p
  simp only [generate,data,tagged,toNode,List.flatMap_map,place,Named.update,
    Named.source,List.map_flatMap]
  apply congrArg (fun f => ts.data.flatMap f)
  funext t
  have he : (toRule G ts ss t).src = number ss (G.src t) := by
    rw [toRule]
    cases G.kids t <;> rfl
  simp only [he,beq_iff_eq,(number_inj ss).eq_iff]
  split
  · exact terms_eq G A ts ss qs ks i j q t
  · rfl

end IntervalSums.Machine.ReaderData
