/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniqueness of the sparse projection on the output tape

For fixed names and list orders the tape determines the exact flow
constraints and the rational projection, including the price budget.
This also checks the encodings of empty edge and address lists.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal Path Path.Compile Words Words.Lists.Input

section
variable {V G : Type} {n : ℕ} {a b : Plan V G n}

theorem stage_equal (h : a.input = b.input) (j : Fin (n+1)) :
    (a.stage j).input = (b.stage j).input := by
  obtain ⟨hl,hr⟩ := frame_inj h
  cases j using Fin.cases with
  | zero => exact hl
  | succ k =>
    have hh := rows_injective hr
    simp only [Plan.rest,List.map_reverse,List.map_ofFn,List.reverse_inj,List.ofFn_injective.eq_iff]
      at hh
    exact congrFun hh k

theorem entry_equal (h : a.input = b.input) (ho : a.order = b.order)
    (j : Fin (n+1)) (e : G) : (a.stage j).entry e = (b.stage j).entry e := by
  have hh := rows_injective (stage_equal h j)
  change a.order.data.map (a.stage j).entry = b.order.data.map (b.stage j).entry at hh
  rw [← ho] at hh
  exact List.map_inj_left.mp hh e (a.order.complete e)

theorem reward_equal (h : a.input = b.input) (ho : a.order = b.order) :
    a.reward = b.reward := by
  funext j e
  have g := (frame_inj (frame_inj (frame_inj (entry_equal h ho j e)).2).2).2
  exact Codec.rat.injective (frame_inj g).2

theorem endpoints_equal (h : a.input = b.input) (ho : a.order = b.order)
    (hn : a.node = b.node) :
    a.src = b.src ∧ a.dst = b.dst ∧ a.allow = b.allow := by
  have g (j e) := frame_inj (frame_inj (entry_equal h ho j e)).2
  refine ⟨?_,?_,?_⟩
  · funext e
    have hh : a.node (a.src e) = b.node (b.src e) := (g 0 e).1
    rw [← hn] at hh
    exact a.node_inj hh
  · funext e
    have hh : a.node (a.dst e) = b.node (b.dst e) := (frame_inj (g 0 e).2).1
    rw [← hn] at hh
    exact a.node_inj hh
  · funext j e
    exact List.cons.inj (frame_inj (frame_inj (g j e).2).2).1 |>.1

end

namespace Sparse

variable {V G C D : Type} {n u B : ℕ} [Fintype C] [DecidableEq C]
    {s t : Sparse V G C D u B n}

structure SameNames (s t : Sparse V G C D u B n) : Prop where
  node : s.graph.node = t.graph.node
  edge : s.graph.edge = t.graph.edge
  coords : s.graph.cs = t.graph.cs
  arcs : s.graph.gs = t.graph.gs
  addresses : s.ds = t.ds

theorem SameNames.order (hn : SameNames s t) :
    s.graph.plan.order = t.graph.plan.order := by
  change Counter.order u B s.graph.cs s.graph.gs = Counter.order u B t.graph.cs t.graph.gs
  rw [hn.coords,hn.arcs]

theorem decode (hn : SameNames s t) (h : s.encode = t.encode) :
    s.bound = t.bound ∧ s.net = t.net ∧ s.graph.reward = t.graph.reward ∧
      s.score = t.score := by
  obtain ⟨hb,hc⟩ := frame_inj h
  have hb' : s.bound = t.bound := Codec.rat.injective hb
  obtain ⟨ha,hs⟩ := frame_inj hc
  have hr : s.graph.reward = t.graph.reward := reward_equal ha hn.order
  refine ⟨hb',?_,hr,?_⟩
  · have hh : s.graph.plan.node = t.graph.plan.node := by
      change Counter.nodeName s.graph.node s.graph.cs.data =
        Counter.nodeName t.graph.node t.graph.cs.data
      rw [hn.node,hn.coords]
    obtain ⟨hl,hd,hp⟩ := endpoints_equal ha hn.order hh
    unfold net
    rw [hl,hd,hp,hb',hr]
  · have hh := rows_injective hs
    rw [← hn.addresses] at hh
    funext d
    exact reward_equal (List.map_inj_left.mp hh d (s.ds.complete d)) hn.order

theorem projection_unique [Fintype G] [DecidableEq V]
    {E : Type} [AddCommGroup E] [Module ℝ E] (orig : Fin (n+1) → G → E)
    (hn : SameNames s t) (h : s.encode = t.encode) :
    s.projection orig = t.projection orig := by
  obtain ⟨hb,hg,hr,hs⟩ := decode hn h
  unfold projection out
  rw [hb,hg,hr,hs]

end Sparse
end IntervalSums.Machine.VectorLP
