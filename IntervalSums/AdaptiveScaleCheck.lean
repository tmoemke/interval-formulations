/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleHistory

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 13 on four tapes

The input contains the scale parameters, the operations on the path to
the pivot, its local index, its two final upper counts and the batch size.
The output contains the rejection bit, the two lists and the rational
estimate. No extra data describing the recursion or the actual loads are
supplied to the machine.
-/
namespace IntervalSums.AdaptiveScale
open Machine

structure Check where
  run : Run
  n : ℕ
  j : ℕ
  L : ℚ
  s : ℚ
  p : ℕ
  q : ℕ
  batch : ℕ

namespace Check

def input (v : Check) := Frame.encode v.run.input
  (Frame.encode (ratField v.L)
    (Frame.encode (Frame.encode (ratField v.s) (field v.n))
      (Frame.encode (Frame.encode (field v.j) (field v.batch))
        (Frame.encode (field v.p) (field v.q)))))

def cost (v : Check) := v.input.length + v.run.init.levels

def finalState (v : Check) := Acc.run v.run.init.levels v.run.ops

def probe (v : Check) : Probe :=
  ⟨v.n,v.j,v.L,v.run.init.δ,v.s,v.finalState.code,v.p,v.q,v.batch⟩

def output (v : Check) := Frame.encode v.finalState.tape v.probe.output

theorem pt : PT cost input output := by
  have hb : Short cost input := (Bound.base _).mono (fun _ => Nat.le_add_right _ _)
  have hk : Bound cost (fun v => v.run.cost) := (Bound.base _).mono (fun v => by
    simp only [cost,input,Frame.length_encode,Run.cost]
    omega)
  have z := PT.id hb
  unfold input at z
  have hs : PT cost input (fun v => v.finalState.tape) :=
    z.left.comp ((Run.pt.pull run).relax hk)
  have h := hs
  unfold Acc.tape at h
  have hr := z.left
  unfold Run.input Init.input at hr
  have hp : PT cost input (fun v => v.probe.input) :=
    h.right.pair ((z.right.left.pair hr.left.right).pair z.right.right)
  exact hs.pair (hp.comp ((Probe.pt.pull probe).relax hp.output))

theorem tapes : Tapes cost input output := pt.tapes

/-- Acceptance is equivalent to *every* passed profile fitting the cap.
On acceptance the exact grid profiles can be recovered, their actual
bit length has the claimed bound, and the estimate obeys Corollary 13. -/
theorem correct {v : Check} {W : ℕ} {ok : Prop}
    {x : Profile v.n} {u : Fin v.n → ℚ}
    (h : History v.L v.run.init.δ v.run.init.B W v.run.ops v.s x u ok)
    (hl : 0 < v.L) (hd : 0 < v.run.init.δ) (hB : 0 ≤ v.run.init.B)
    (r : Reports v.n W) (j : Fin v.n)
    (hj : v.j = j.val) (hp : v.p = r.left j) (hq : v.q = r.right j) :
    let E := v.probe.value - load v.L v.s u r j v.batch
    (v.finalState.bad = false ↔ ok) ∧ (ok →
      v.finalState.code.decode v.n = x ∧
      v.finalState.code.tape.length ≤ 3*v.run.init.levels*(4*(v.n.log2+1)+3)+1 ∧
      0 ≤ E ∧ E ≤ 2*v.s*(W/v.L + 2*v.run.init.δ)) := by
  obtain ⟨ha,hc⟩ := h.correct hl hd hB
  refine ⟨ha,fun ho => ?_⟩
  have hs := Code.correct (hc ho)
  exact ⟨hs.1,hs.2,Probe.correct (v := v.probe) h.branch hl hd (hc ho) r j hj hp hq⟩

end Check
end IntervalSums.AdaptiveScale

