/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleControl

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Four-tape bounds for the scale operations

Initialization is output-sensitive in the number of grid levels.
Subsequent polynomial bounds use only the actual input tape length,
including the current state. The bounds hold even for a rejected change.
-/
namespace IntervalSums.AdaptiveScale
open Machine Machine.SumProgram Machine.Multitape

/-- Fixed finite control, transition count and space on all four tapes. -/
def Tapes {ι : Type} (R : ι → ℕ) (input output : ι → Tape) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ v : ι,
    let tm := compile p.machine
    let src := setup (p.start, streams (input v) [])
    let T := (R v + 2)^k
    ∃ j ≤ T, ∃ q, tm.Halts j src (setup (q,streams (output v) [])) ∧
      ∀ a ≤ j, ∀ b, tm.run a src = some b →
        space b.2 ≤ (input v).length + 4*T + 4

structure Init where
  B : ℚ
  δ : ℚ

namespace Init

def input (v : Init) := Frame.encode (ratField v.B) (ratField v.δ)
def levels (v : Init) := ⌊v.B/v.δ⌋₊
def cost (v : Init) := v.input.length + v.levels
def output (v : Init) := (zero v.levels).tape

theorem pt : PT cost input output := by
  have hb : Short cost input := (Bound.base _).mono (fun _ => Nat.le_add_right _ _)
  have hk : Bound cost levels := (Bound.base _).mono (fun _ => Nat.le_add_left _ _)
  have h := PT.id hb
  unfold input at h
  exact zero_pt ((h.left.divRat h.right).floorRat.ticksNat hk)

theorem tapes : Tapes cost input output := pt.tapes

end Init

structure Step where
  op : Command
  code : Code

namespace Step

def input (v : Step) := Frame.encode v.op.tape v.code.tape
def output (v : Step) := Frame.encode [v.op.reject v.code] (v.op.result v.code).tape

theorem pt : PT (fun v => v.input.length) input output := by
  have h : PT (fun v => v.input.length) input input := PT.id (Bound.base _)
  unfold input at h
  obtain ⟨hr,hc⟩ := Command.pt h.left h.right
  exact hr.pair hc

theorem tapes : Tapes (fun v => v.input.length) input output := pt.tapes

end Step

structure Probe where
  n : ℕ
  j : ℕ
  L : ℚ
  δ : ℚ
  s : ℚ
  code : Code
  p : ℕ
  q : ℕ
  batch : ℕ

namespace Probe

def input (v : Probe) := Frame.encode v.code.tape
  (Frame.encode (Frame.encode (ratField v.L) (ratField v.δ))
    (Frame.encode (Frame.encode (ratField v.s) (field v.n))
      (Frame.encode (Frame.encode (field v.j) (field v.batch))
        (Frame.encode (field v.p) (field v.q)))))

def value (v : Probe) := query v.n v.j v.L v.δ v.s v.code v.p v.q v.batch
def output (v : Probe) := ratField v.value

theorem pt : PT (fun v => v.input.length) input output := by
  have h : PT (fun v => v.input.length) input input := PT.id (Bound.base _)
  unfold input at h
  have a := h.right.left
  have b := h.right.right.left
  have c := h.right.right.right
  exact query_pt h.left a.left a.right b.left b.right c.left.left c.right.left
    c.right.right c.left.right

theorem tapes : Tapes (fun v => v.input.length) input output := pt.tapes

variable {W K : ℕ} {v : Probe} {x : Profile v.n} {u : Fin v.n → ℚ}

theorem exact (hc : v.code.represents K x) (r : Reports v.n W) (j : Fin v.n)
    (hj : v.j = j.val) (hp : v.p = r.left j) (hq : v.q = r.right j) :
    v.value = estimate v.L v.δ v.s x r j v.batch := by
  simp only [value,query,hj,hp,hq,estimate,incoming,hc.1.exact,← Fin.val_rev,
    hc.2.exact,Function.comp_apply,Fin.rev_rev]

/-- End-to-end error guarantee for the rational value returned by the probe. -/
theorem correct (h : Branch v.L v.δ W v.s x u) (hl : 0 < v.L) (hd : 0 < v.δ)
    (hc : v.code.represents K x) (r : Reports v.n W) (j : Fin v.n)
    (hj : v.j = j.val) (hp : v.p = r.left j) (hq : v.q = r.right j) :
    let E := v.value - load v.L v.s u r j v.batch
    0 ≤ E ∧ E ≤ 2*v.s*(W/v.L + 2*v.δ) := by
  rw [exact hc r j hj hp hq]
  exact h.pivot hl hd r j v.batch

end Probe

/-- All three programs are uniform in the number of positions, the number
of levels, all rational parameters, all multiplicities and the branch. -/
theorem tapes :
    Tapes Init.cost Init.input Init.output ∧
    Tapes (fun v => v.input.length) Step.input Step.output ∧
    Tapes (fun v => v.input.length) Probe.input Probe.output :=
  ⟨Init.tapes,Step.tapes,Probe.tapes⟩

end IntervalSums.AdaptiveScale

