/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedPayloadPT
public import IntervalSums.AdaptiveCapPivotPT
public import IntervalSums.ServiceDPTask

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The finite capacity input and its printed product columns -/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord MixedTransfer
noncomputable section

variable (C : Case)

def book (solve : Bool) : Book (layout C.X C.B) C.P where
  ss := C.states
  tt := C.rules
  initial := [beginAt (initial C.n)]
  nodup := List.nodup_singleton _
  root _ := List.mem_singleton
  sk := C.node
  rk := C.raw
  ak := C.key
  si := C.node_inj
  ri := C.raw_inj
  ai := C.inj
  value := C.payload solve

abbrev Graph (q : ℕ) := GraphBook (C.X.reports C.B q C.ε C.T)

def task (H : C.Graph 1) : ServiceDP.Task where
  C := C
  graph := H
  book := C.book true
  payload _ := rfl

variable (q : ℕ) (H : C.Graph q)

abbrev printer := (C.book false).productList H

def credit (t : Act C.X C.B) := ServiceDP.outputs t

abbrev Rul := ShortRule C.B C.X C.P C.ε C.T (C.book false).deck q

def coeff : Output (C.Rul q) (Exact C.G C.I C.n) C.I where
  exact d t := ServiceDP.weight d (C.credit t.1.val.val.1)
  reward i t := C.component i (C.donation t.1.val.val.1)
  price t := C.due t.1.val.val.1

theorem coeff_eq : C.coeff q =
    short_out C.B C.X C.P C.ε C.T (C.book false).deck q C.μ := by
  have he : (C.coeff q).exact =
      (short_out C.B C.X C.P C.ε C.T (C.book false).deck q C.μ).exact := by
    funext d t
    exact ServiceDP.marks_correct t d
  have hr : (C.coeff q).reward =
      (short_out C.B C.X C.P C.ε C.T (C.book false).deck q C.μ).reward := by
    funext i t
    change (C.component i (C.donation t.1.val.val.1) : ℝ) =
      output (C.book false).deck.grammar (C.X.reports C.B q C.ε C.T)
        ((short C.B C.X C.P C.ε C.T (C.book false).deck).estimate i) 0 t
    rw [original_output,C.component_eq]
    have hz (ps : List (Node C.X C.B ⊕ Letter C.G C.n C.B)) :
        fees (0 : Letter C.G C.n C.B → ℝ) ps = 0 := by
      induction ps with
      | nil => rfl
      | cons a _ ih => cases a <;> simp [fees] at * <;> assumption
    rw [hz,add_zero]
    rfl
  have hp : (C.coeff q).price =
      (short_out C.B C.X C.P C.ε C.T (C.book false).deck q C.μ).price := by
    funext t
    change (C.due t.1.val.val.1 : ℝ) =
      output (C.book false).deck.grammar (C.X.reports C.B q C.ε C.T)
        0 (C.X.readPrice C.ε C.T C.μ) t
    rw [original_output,C.due_eq,Pi.zero_apply,zero_add]
  exact (congrArg (fun a => Output.mk a (C.coeff q).reward (C.coeff q).price) he).trans
    ((congrArg (fun b => Output.mk _ b (C.coeff q).price) hr).trans
      (congrArg (fun c => Output.mk _ _ c) hp))

theorem coeff_realizes (hn : 0 < C.n) (hu : C.P.u = C.X.u) (hε : 0 < C.ε)
    (ht : C.X.Good C.B q C.ε C.μ C.T) :
    Realizes (C.X.problem (C.P.C*C.P.h)) (C.coeff q)
      (short_gram C.B C.X C.P C.ε C.T (C.book false).deck q) C.μ C.ε q := by
  rw [coeff_eq]
  exact short_realizes _ _ _ _ _ _ _ _ hn hu hε ht

end
end IntervalSums.MixedPivot.Case
