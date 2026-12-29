/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScalePieces

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A branch with physical two-sided states from the departing scales -/
namespace IntervalSums.AdaptiveScale.Carry
open Adaptive Machine

structure Cut where
  n : ℕ
  a : ℕ
  m : ℕ
  rise : Bool
  s : ℚ
  t : ℚ
  data : Data

def Cut.op (L δ : ℚ) (v : Cut) : Command :=
  ⟨v.n,v.a,v.m,v.rise,L,δ,v.s,v.t,v.data.inc v.m⟩

/-- On a scale change, only the sparse tree summaries and the newly
introduced exact terms are used as input. The history of individual
insertions at that scale need not be retained. -/
inductive Passes (L δ B : ℚ) (C h : ℕ) :
    List Cut → {n : ℕ} → ℚ → Profile n → (Fin n → ℚ) → Prop → Prop
  | start {n} {s : ℚ} (hs : 0 < s) :
      Passes L δ B C h [] s (.empty n) (fun _ => 0) True
  | same {n m a : ℕ} {s : ℚ} {x : Profile n} {u : Fin n → ℚ}
      {l : List Cut} {ok : Prop} (prev : Passes L δ B C h l s x u ok)
      (hi : a + m ≤ n) (z : Data) :
      Passes L δ B C h (l ++ [⟨n,a,m,false,s,s,z⟩]) s
        (x.restrict (interval a hi)) (u ∘ interval a hi) ok
  | rise {n m a : ℕ} {s t : ℚ} {x : Profile n} {u : Fin n → ℚ}
      {l : List Cut} {ok : Prop} {K : Cell} {f : Load}
      (prev : Passes L δ B C h l s x u ok)
      (hi : a + m ≤ n) (ht : 2*s ≤ t) (z : Data)
      (g : z.view.Valid C h) (e : z.root.Fits h)
      (tr : z.view.Tracks z.root K f) (dom : ∀ i : Fin m, K.Has (z.base+i.val))
      (d : Extra ℚ m) (hm : ∀ i : Fin m, mass z.minus i.val = d.left i)
      (hp : ∀ i : Fin m, mass z.plus i.val = d.right i.rev) :
      Passes L δ B C h (l ++ [⟨n,a,m,true,s,t,z⟩]) t
        (change L δ s t (x.restrict (interval a hi)) (ofView g e tr dom) d)
        (charge L s (u ∘ interval a hi) (ofView g e tr dom) d)
        (ok ∧ Fits δ t B
          (change L δ s t (x.restrict (interval a hi)) (ofView g e tr dom) d))

variable {C h n : ℕ} {L δ B s : ℚ} {l : List Cut} {ok : Prop}
    {x : Profile n} {u : Fin n → ℚ}

theorem Passes.history (hh : Passes L δ B C h l s x u ok) :
    History L δ B (C*h) (l.map (Cut.op L δ)) s x u ok := by
  induction hh with
  | start hs => exact .start hs
  | @same n m a s x u l ok _ hi z ih =>
    rw [List.map_append]; exact .same ih hi (z.inc m)
  | @rise n m a s t x u l ok K f _ hi ht z g e tr dom d hm hp ih =>
    rw [List.map_append]
    exact .rise ih hi ht _ _ _ (z.agrees g e tr dom d hm hp)

structure Request where
  init : Init
  L : ℚ
  s : ℚ
  cuts : List Cut
  n : ℕ
  j : ℕ
  batch : ℕ
  base : ℕ
  root : Cell
  view : View

namespace Request

def evaluator (v : Request) : Check :=
  ⟨⟨v.init,v.cuts.map (Cut.op v.L v.init.δ)⟩,v.n,v.j,v.L,v.s,
    v.view.read v.root true true (v.base+v.j),
    v.view.read v.root false true (v.base+v.j),v.batch⟩

def output (v : Request) := v.evaluator.output

def actual (v : Request) (u : Fin v.n → ℚ) (j : Fin v.n) (f : Load) : ℚ :=
  u j + v.s/v.L * (f true (v.base+j.val) + f false (v.base+j.val) + v.batch : ℕ)

/-- Corollary 13 with departing compressed trees, exact batch at the
current pivot and cap failure detected along the entire branch. -/
theorem correct {v : Request} {y : Profile v.n} {u : Fin v.n → ℚ}
    {K : Cell} {f : Load}
    (path : Passes v.L v.init.δ v.init.B C h v.cuts v.s y u ok)
    (hl : 0 < v.L) (hd : 0 < v.init.δ) (hB : 0 ≤ v.init.B)
    (g : v.view.Valid C h) (e : v.root.Fits h) (tr : v.view.Tracks v.root K f)
    (dom : ∀ i : Fin v.n, K.Has (v.base+i.val)) (j : Fin v.n) (hj : v.j = j.val) :
    let a := v.evaluator.finalState
    let E := v.evaluator.probe.value - v.actual u j f
    (a.bad = false ↔ ok) ∧ (ok →
      a.code.decode v.n = y ∧
      a.code.tape.length ≤ 3*v.init.levels*(4*(v.n.log2+1)+3)+1 ∧
      0 ≤ E ∧ E ≤ 2*v.s*(((C*h : ℕ) : ℚ)/v.L + 2*v.init.δ)) := by
  apply Check.correct (v := v.evaluator) path.history hl hd hB (ofView g e tr dom) j hj
  · simp only [evaluator,ofView,hj]
  · simp only [evaluator,ofView,hj]

end Request
end IntervalSums.AdaptiveScale.Carry
