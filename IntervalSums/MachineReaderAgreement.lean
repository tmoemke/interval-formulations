/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderMatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The product table agrees in order and content with the Gram plan
-/
namespace IntervalSums.Machine.ReaderData
open Enumerate (Input)
open Flow Flow.TreeGram
open AllGram (place)
set_option maxHeartbeats 600000

variable {S T C D : Type} [DecidableEq S] [DecidableEq T]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i, Input (Q i)) (ks : Input (Signed.Fields C D))
    [DecidableEq C] [DecidableEq D]

theorem expand {α β : Type} (x : List α) (y : List β) :
    x ×ˢ y = x.flatMap (fun a => y.map (fun b => (a,b))) := rfl

theorem bind_eq {α : Type} (f : Group → List α) (h : AllGram.Index S Q → α)
    (hs : ∀ i j, f (members A ts qs ks i j) =
      (prodOrder ss (pairOrder qs i j)).data.map (fun p => h (place i j p))) :
    (allGroups (data G A ts ss qs ks)).flatMap f = (order ss qs ks).data.map h := by
  simp only [groups_eq,List.flatMap_map,expand,List.flatMap_assoc,hs,order,sigmaOrder,
    List.sigma,List.map_flatMap,List.map_map,Function.comp_def,place]

theorem labels_eq :
    (build (data G A ts ss qs ks)).names = (order ss qs ks).data.map (ref ss qs ks) := by
  apply bind_eq G A ts ss qs ks (labels (data G A ts ss qs ks).nodes)
  intro i j
  rw [labels,indices_eq,List.map_map]
  rfl

theorem updates_eq :
    (build (data G A ts ss qs ks)).updates =
    (order ss qs ks).data.map (fun v =>
      (Named.update G A ts (pairOrder qs) v).map (Named.name (ref ss qs ks))) := by
  apply bind_eq G A ts ss qs ks
    (updates (data G A ts ss qs ks).nodes (data G A ts ss qs ks).rules)
  intro i j
  rw [updates,indices_eq,List.map_map]
  apply congrArg (fun f => List.map f _)
  funext p
  exact generate_eq G A ts ss qs ks i j p

theorem final_eq (i j : Signed.Fields C D) :
    roots (data G A ts ss qs ks).nodes (members A ts qs ks i j) =
    Named.last (ref ss qs ks) G (A j) (A i) (place j i) (pairOrder qs j i) ss := by
  rw [roots,show (members A ts qs ks i j).swap = members A ts qs ks j i from rfl,
    indices_eq,List.map_map]
  simp only [Named.last,prodOrder,expand,List.map_flatMap,List.map_map,Function.comp_def,
    finish,tagged,toNode,matched,decide_eq_true_eq]
  rfl

theorem roots_eq :
    (build (data G A ts ss qs ks)).roots = ks.data.flatMap (fun i => ks.data.map fun j =>
      Named.last (ref ss qs ks) G (A j) (A i) (place j i) (pairOrder qs j i) ss) := by
  change (allGroups (data G A ts ss qs ks)).map _ = _
  simp only [groups_eq,expand,List.map_flatMap,List.map_map,Function.comp_def,final_eq]

variable [Fintype S]

theorem build_eq :
    build (data G A ts ss qs ks) =
      Named.plan G A ts ss (pairOrder qs) ks.data (order ss qs ks) (ref ss qs ks) := by
  have hn := labels_eq G A ts ss qs ks
  have hu := updates_eq G A ts ss qs ks
  have hr := roots_eq G A ts ss qs ks
  simp only [build] at hn hu hr
  rw [build,Named.plan,hn,hu,hr]
  simp only [data,List.length_map,GramDot.length_order]

end IntervalSums.Machine.ReaderData
