/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathCounter
public import IntervalSums.MachinePathNames
public import IntervalSums.MachineWordsLists
public import Mathlib.Data.List.FinRange

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A concrete duplicate-free order for the counter graph
-/
namespace IntervalSums.Machine.Path.Counter
open Enumerate (Input)
open CutGraph.Enumeration CutLocal
open Words.Lists.Input (frame_inj rows_injective)

variable {V G C : Type} {N B : Nat}

theorem field_inj {a b : Nat} (h : field a = field b) : a = b := by
  have he := read_field a []
  rw [h,read_field] at he
  exact (Prod.mk.inj he).1.symm

theorem state_inj (cs : Input C) : Function.Injective (stateName (N := N) (B := B) cs.data) := by
  intro u v he
  have h := List.map_inj_left.mp (rows_injective he)
  funext c
  obtain ⟨hl,hr⟩ := frame_inj (h c (cs.complete c))
  refine Prod.ext (Fin.ext (field_inj hl)) (Fin.ext ?_)
  simpa only [length_ticks] using congrArg List.length hr

theorem node_inj (cs : Input C) {name : V → Tape} (h : Function.Injective name) :
    Function.Injective (nodeName (N := N) (B := B) name cs.data) := by
  intro u v e
  obtain ⟨hl,hr⟩ := frame_inj e
  exact Prod.ext (h hl) (state_inj cs hr)

theorem edge_inj (cs : Input C) {name : G → Tape} (h : Function.Injective name) :
    Function.Injective (edgeName (N := N) (B := B) name cs.data) := by
  intro u v e
  obtain ⟨hl,hr⟩ := frame_inj e
  obtain ⟨h₁,h₂⟩ := frame_inj hr
  exact Prod.ext (h hl) (Prod.ext (state_inj cs h₁) (state_inj cs h₂))

variable [DecidableEq C] [Fintype C]

theorem states_nodup (cs : Input C) : (states N B cs.data).Nodup := by
  let l := states N B cs.data
  have he : l.toFinset = Finset.univ := by
    ext v
    exact iff_of_true (List.mem_toFinset.mpr (states_complete cs.complete v))
      (Finset.mem_univ _)
  have hc : cs.data.length = Fintype.card C := cs.read.length
  have hl : l.toFinset.card = l.length := by
    rw [he,Finset.card_univ]
    simp only [l,states,assignments_length,List.length_product,List.length_finRange,
      hc,State,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [List.card_toFinset] at hl
  have heq : l.dedup = l := (List.dedup_sublist l).eq_of_length hl
  change l.Nodup
  exact heq ▸ (List.nodup_dedup l : l.dedup.Nodup)

def order (N B : Nat) (cs : Input C) (gs : Input G) : Input (Edge G C N B) where
  data := edges N B cs.data gs.data
  nodup := gs.nodup.product ((states_nodup cs).product (states_nodup cs))
  complete := edges_complete N B cs.complete gs.complete

theorem order_length (cs : Input C) (gs : Input G) :
    (order N B cs gs).data.length =
      gs.data.length * (((N+1)*2^B)^cs.data.length)^2 :=
  edges_length N B cs.data gs.data

def names (N B : Nat) (cs : Input C) (gs : Input G) (node : V → Tape) (edge : G → Tape)
    (hn : Function.Injective node) (he : Function.Injective edge) : Names V G C N B :=
  ⟨nodeName node cs.data,edgeName edge cs.data,node_inj cs hn,edge_inj cs he,order N B cs gs⟩

end IntervalSums.Machine.Path.Counter
