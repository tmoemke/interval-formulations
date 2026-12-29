/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeWord
public import IntervalSums.EnumerateWork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar dynamic program on a tape of priced productions

For this stage the input is the finite list of states and the legal
rules with their prices. The order of the rules is the original
candidate order. Sorting, keeping the best accepted root, and reading
the letters back in position order all take place on tape.
-/
namespace IntervalSums.Machine.TreeDP
open Protocol Enumerate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

structure Scalar (n H D m : Nat) (S A I Z : Type) [DecidableEq S] where
  P : Instance n A S I Z
  X : Fin n → A → Nat
  δ : ℝ
  W : Decorated.Rules (Tag n m)
  hD : 0 < D
  s : Input S
  a : Input A
  judge : Test P X δ H D W
  roots : Roots P X δ H D W
  f : Decorated.Tuple P X δ H D W → Rat
  key : Decorated.State n H D S (Tag n m) → Tape
  label : A → Tape
  unique : Function.Injective key

namespace Scalar
variable {n H D m : Nat} {S A I Z : Type} [DecidableEq S] (p : Scalar n H D m S A I Z)

def system : TreeDP.Data (Decorated.State n H D S (Tag n m))
    (Decorated.Tuple p.P p.X p.δ H D p.W) where
  G := Decorated.grammar p.P p.X p.δ H D p.W
  eq := sourceDecEq
  root := p.roots
  price := p.f
  message := send p.label
  key := p.key
  inj := p.unique
  states :=
    let states := sources n H m p.hD p.s
    ⟨states.entries,states.nodup,states.listed⟩
  rules := (tuples p.judge p.hD p.s p.a).entries
  complete := (tuples p.judge p.hD p.s p.a).listed

theorem bounded : p.system.Bounded ((n+1)*(H+2)) :=
  fun _ _ h => partial_nodes h

def answer := (run p.hD p.s p.a p.judge p.roots p.f).answer

def dataMarks := (p.answer.map (fun v => messages p.label v.1)).getD []

def print (l : Option (List A)) :=
  match l with
  | none => [false]
  | some a => true :: table p.label a

def result := p.print (execute p.hD p.s p.a p.judge p.roots p.f).1

theorem answer_eq : p.system.answerCell = view (send p.label) p.answer := rfl

theorem emitted : TreeDP.word p.system.answerCell = table mark p.dataMarks := by
  rw [answer_eq,dataMarks]
  cases p.answer with
  | none => rfl
  | some v => exact emit_eq p.label v.1

theorem printed :
    (if p.system.answerCell.isSome then true :: orderWord n p.dataMarks else [false]) =
      p.result := by
  rw [answer_eq,dataMarks,result,execute_eq,Enumerate.word]
  change (if (view (send p.label) p.answer).isSome then _ else _) =
    p.print ((p.answer.bind (fun z => extract z.1)).map List.ofFn)
  cases hv : p.answer with
  | none => rfl
  | some v =>
    obtain ⟨t,q⟩ := v
    have ht := (run_optimal p.hD p.s p.a p.judge p.roots p.f hv).1
    obtain ⟨hy,_⟩ := Decorated.sound ht
    obtain ⟨a,_,_,he⟩ := Ordinary.sound hy
    rw [Option.bind_some,extract_eq he,Option.map_some]
    exact congrArg (true :: ·) (word_eq p.label he)

def input := Frame.encode (ticks n) (Frame.encode (ticks H) p.system.input)
end Scalar

variable {ι : Type} {R n H D m : ι → Nat} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, DecidableEq (S i)]
    (p : (i : ι) → Scalar (n i) (H i) (D i) (m i) (S i) (A i) (I i) (Z i))

theorem scalar_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).result) := by
  have hn := h.left
  have hb := (hn.count_bound.inc 1).mul (h.right.left.count_bound.inc 2)
  have he := solve_pt (d := fun i => (p i).system) h.right.right hb (fun i => (p i).bounded)
  have hw := he.right.right.eq (z := fun i => table mark (p i).dataMarks)
    (fun i => (p i).emitted)
  have hw' := (PT.const h.input [true]).append (order_pt hw hn)
  exact (he.left.ite hw' (PT.const h.input [false])).eq (fun i => (p i).printed)

theorem scalar_tapes :
    ∃ (q : SumProgram.Prog) (k : Nat), ∀ i,
      Assemble.Computes q (((p i).input.length+2)^k) (p i).input (p i).result := by
  obtain ⟨q,k,h⟩ := (scalar_pt p (PT.id (Bound.base (fun i => (p i).input.length)))).tapes
  refine ⟨q,k,fun i => ?_⟩
  obtain ⟨t,ht,v,hv,hs⟩ := h i
  exact ⟨t,ht,v,hv,fun j hj z hz => (hs j hj z hz).trans (by omega)⟩

end IntervalSums.Machine.TreeDP
