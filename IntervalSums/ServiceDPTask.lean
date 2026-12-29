/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPGoal
public import IntervalSums.ServiceDPSparse
public import IntervalSums.MixedPayload

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The service DP for the actual common-word product -/
namespace IntervalSums.ServiceDP
open MixedService MixedPivot MixedTransfer CutCommonWord Adaptive.Cap Machine
noncomputable section

set_option maxHeartbeats 800000

/-- Only the sparse product tape is input to the optimizer. This type
indexes its mathematical specifications, including the names to emit. -/
structure Task where
  C : Case
  book : Book (layout C.X C.B) C.P
  graph : GraphBook (C.X.reports C.B 1 C.ε C.T)
  payload : ∀ t, book.value t = C.payload true t

namespace Task

variable (v : Task)

abbrev grammar := short_gram v.C.B v.C.X v.C.P v.C.ε v.C.T v.book.deck 1
abbrev values := short_out v.C.B v.C.X v.C.P v.C.ε v.C.T v.book.deck 1 v.C.μ

def data : ServiceDP.Data v.grammar (Exact v.C.G v.C.I v.C.n) where
  binary := short_binary
  price t := v.C.penalty t.1.val.val.1
  outputs t := ServiceDP.outputs t.1.val.val.1
  name := v.C.name
  distinct := v.C.name_inj
  key := (v.book.common v.graph).tuple
  inj := (v.book.product_names v.graph).1
  states := (v.book.common v.graph).allStates
  rules := (v.book.common v.graph).allRules.data
  complete := (v.book.common v.graph).allRules.complete

def source : Source v.data where
  roots := (v.book.productList v.graph).roots
  root_iff := (v.book.productList v.graph).roots_iff
  rule := (v.book.common v.graph).productRule
  letter := v.graph.arc

def input := v.book.productTape v.graph
def output := v.data.output
def limit := v.C.n + v.C.n + Fintype.card v.C.I
def cost := v.input.length + v.limit

theorem input_eq : v.input = v.source.tape := by
  have he : (fun t : ShortRule v.C.B v.C.X v.C.P v.C.ε v.C.T v.book.deck 1 =>
      v.book.value t.1.val.val.1) = v.data.value := by
    funext t
    rw [v.payload]
    rfl
  exact congrArg ((v.book.productList v.graph).sparse (v.book.common v.graph).tuple
    (v.book.common v.graph).productRule v.graph.arc) he

theorem valid_bound : ShortTrees v.grammar v.limit := short_trees

theorem price_correct (t : ShortRule v.C.B v.C.X v.C.P v.C.ε v.C.T v.book.deck 1) :
    (v.data.price t : ℝ) = penalized v.values v.C.μ t := by
  rw [original_price]
  exact v.C.penalty_eq _

structure Hyp (η : ℝ) : Prop where
  positive : 0 < v.C.n
  same : v.C.P.u = v.C.X.u
  accurate : 0 < v.C.ε
  reports : v.C.X.Good v.C.B 1 v.C.ε v.C.μ v.C.T
  nonneg : ∀ i, 0 ≤ v.C.μ i
  weights : ∑ i, v.C.μ i = 1
  left : 0 ≤ η
  right : η ≤ 1
  slack : ∀ j, 1 ≤ j → j ≤ v.C.n → ((v.C.P.C*v.C.P.h : ℕ) : ℝ) ≤ η * v.C.X.u j

def guarantee (η : ℝ) :=
  Goal v.C.X (v.C.P.C*v.C.P.h) η v.C.ε v.C.μ v.C.name v.output

theorem correct {η : ℝ} (h : v.Hyp η) : v.guarantee η :=
  ServiceDP.correct _ _ v.data h.left h.right h.slack
    (short_realizes _ _ _ _ _ _ _ _ h.positive h.same h.accurate h.reports)
    h.nonneg h.weights h.accurate.le v.price_correct marks_correct

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {F : ι → Task}

theorem pt (h : PT R x (fun i => (F i).input)) (b : Bound R (fun i => (F i).limit)) :
    PT R x (fun i => (F i).output) :=
  sparse_pt (σ := fun i => (F i).source) (h.eq (fun i => (F i).input_eq)) b
    (fun i => (F i).valid_bound)

end Task
end
end IntervalSums.ServiceDP
