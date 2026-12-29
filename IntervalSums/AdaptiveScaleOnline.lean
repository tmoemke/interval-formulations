/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleRequest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Online form of Corollary 13

To answer one query or pass to one child, the only stored information
needed is the inherited pair of threshold lists together with the local
endpoint state of Theorem 12. The previous branch is never replayed.
-/
namespace IntervalSums.AdaptiveScale.Carry
open Adaptive Machine

structure Transfer where
  cut : Cut
  L : ℚ
  δ : ℚ
  profiles : Code

namespace Transfer

def input (v : Transfer) := Frame.encode v.cut.tape
  (Frame.encode (Frame.encode (ratField v.L) (ratField v.δ)) v.profiles.tape)

def op (v : Transfer) := v.cut.op v.L v.δ

def output (v : Transfer) :=
  Frame.encode [v.op.reject v.profiles] (v.op.result v.profiles).tape

theorem pt : PT (fun v => v.input.length) input output := by
  have h : PT (fun v => v.input.length) input input := PT.id (Bound.base _)
  unfold input at h
  have c := Cut.pt h.left h.right.left.left h.right.left.right
  obtain ⟨hr,hs⟩ := Command.pt c h.right.right
  exact hr.pair hs

theorem tapes : Tapes (fun v => v.input.length) input output := pt.tapes

variable {v : Transfer} {C h : ℕ} {B : ℚ} {x : Profile v.cut.n}
    {u : Fin v.cut.n → ℚ}

theorem same (hi : v.cut.a + v.cut.m ≤ v.cut.n)
    (path : Branch v.L v.δ (C*h) v.cut.s x u)
    (hc : v.profiles.represents ⌊B/v.δ⌋₊ x) (hs : v.cut.rise = false) :
    let σ := interval v.cut.a hi
    Branch v.L v.δ (C*h) v.cut.s (x.restrict σ) (u ∘ σ) ∧
    v.op.reject v.profiles = false ∧
    (v.op.result v.profiles).represents ⌊B/v.δ⌋₊ (x.restrict σ) :=
  Command.same (op := v.op) (B := B) hi path hc hs

/-- The transition checks the cap even if the new heights would be
too large to store. The outgoing code is used only on acceptance. -/
theorem rise {K : Cell} {f : Load}
    (hi : v.cut.a + v.cut.m ≤ v.cut.n)
    (path : Branch v.L v.δ (C*h) v.cut.s x u)
    (hc : v.profiles.represents ⌊B/v.δ⌋₊ x) (hs : v.cut.rise = true)
    (hl : 0 < v.L) (hd : 0 < v.δ) (ht : 2*v.cut.s ≤ v.cut.t) (hB : 0 ≤ B)
    (g : v.cut.data.view.Valid C h) (e : v.cut.data.root.Fits h)
    (tr : v.cut.data.view.Tracks v.cut.data.root K f)
    (dom : ∀ i : Fin v.cut.m, K.Has (v.cut.data.base+i.val))
    (d : Extra ℚ v.cut.m)
    (hm : ∀ i : Fin v.cut.m, mass v.cut.data.minus i.val = d.left i)
    (hp : ∀ i : Fin v.cut.m, mass v.cut.data.plus i.val = d.right i.rev) :
    let σ := interval v.cut.a hi
    let r := ofView g e tr dom
    let y := change v.L v.δ v.cut.s v.cut.t (x.restrict σ) r d
    Branch v.L v.δ (C*h) v.cut.t y (charge v.L v.cut.s (u ∘ σ) r d) ∧
    (v.op.reject v.profiles = false ↔ Fits v.δ v.cut.t B y) ∧
    (v.op.reject v.profiles = false →
      (v.op.result v.profiles).represents ⌊B/v.δ⌋₊ y) :=
  Command.next (op := v.op) (B := B) hi path hc hs hl hd ht hB _ d
    (v.cut.data.agrees g e tr dom d hm hp)

end Transfer

structure Pivot where
  n : ℕ
  j : ℕ
  L : ℚ
  δ : ℚ
  s : ℚ
  profiles : Code
  base : ℕ
  root : Cell
  view : View
  batch : ℕ

namespace Pivot

def input (v : Pivot) := Frame.encode v.profiles.tape
  (Frame.encode (Frame.encode (ratField v.L) (ratField v.δ))
    (Frame.encode (Frame.encode (ratField v.s) (field v.n))
      (Frame.encode (Frame.encode (field v.j) (field v.batch))
        (Frame.encode (Frame.encode (field v.base) v.root.code) v.view.code))))

def probe (v : Pivot) : Probe :=
  ⟨v.n,v.j,v.L,v.δ,v.s,v.profiles,v.view.read v.root true true (v.base+v.j),
    v.view.read v.root false true (v.base+v.j),v.batch⟩

def output (v : Pivot) := ratField v.probe.value

theorem pt : PT (fun v => v.input.length) input output := by
  have h : PT (fun v => v.input.length) input input := PT.id (Bound.base _)
  unfold input at h
  have a := h.right.left
  have b := h.right.right.left
  have c := h.right.right.right.left
  have z := h.right.right.right.right
  have p (d : Bool) := View.read_pt d true z.right z.left.right (z.left.left.addNat c.left)
  exact query_pt h.left a.left a.right b.left b.right c.left (p true) (p false) c.right

theorem tapes : Tapes (fun v => v.input.length) input output := pt.tapes

theorem correct {v : Pivot} {C h H : ℕ} {K : Cell} {f : Load}
    {x : Profile v.n} {u : Fin v.n → ℚ}
    (path : Branch v.L v.δ (C*h) v.s x u)
    (hc : v.profiles.represents H x) (hl : 0 < v.L) (hd : 0 < v.δ)
    (g : v.view.Valid C h) (e : v.root.Fits h)
    (tr : v.view.Tracks v.root K f) (dom : ∀ i : Fin v.n, K.Has (v.base+i.val))
    (j : Fin v.n) (hj : v.j = j.val) :
    let trueLoad := u j + v.s/v.L * (f true (v.base+j.val) +
      f false (v.base+j.val) + v.batch : ℕ)
    let E := v.probe.value - trueLoad
    0 ≤ E ∧ E ≤ 2*v.s*(((C*h : ℕ) : ℚ)/v.L + 2*v.δ) := by
  apply Probe.correct (v := v.probe) path hl hd hc (ofView g e tr dom) j hj
  · simp only [probe,ofView,hj]
  · simp only [probe,ofView,hj]

end Pivot

/-- Uniform programs for initialization, a single child transition,
a single adaptive pivot, and processing an entire branch. -/
theorem tapes :
    Tapes Init.cost Init.input Init.output ∧
    Tapes (fun v => v.input.length) Transfer.input Transfer.output ∧
    Tapes (fun v => v.input.length) Pivot.input Pivot.output ∧
    Tapes Request.cost Request.input Request.output :=
  ⟨Init.tapes,Transfer.tapes,Pivot.tapes,Request.tapes⟩

end IntervalSums.AdaptiveScale.Carry
