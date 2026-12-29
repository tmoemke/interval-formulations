/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyNeighbor
public import IntervalSums.GramBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A deterministic transition table for the adjacent block test

The transitions run directly on decorated tuples, including unary
transitions with either empty child and continuations inside a leaf.
-/
namespace IntervalSums.Flow.TreeGram

structure Machine (T Q : Type) where
  leaf : T → Q
  unary : T → Q → Q
  split : T → Q → Q → Q
  final : Q → Bool

namespace Machine
variable {T Q : Type} (D : Machine T Q)

def scan : Tree T → Q
  | .leaf t => D.leaf t
  | .unary t x => D.unary t (scan x)
  | .split t x y => D.split t (scan x) (scan y)

def table [DecidableEq Q] : Automaton T Q where
  leaf t q := if q = D.leaf t then 1 else 0
  unary t q i := if q = D.unary t i then 1 else 0
  split t q i j := if q = D.split t i j then 1 else 0
  final q := if D.final q then 1 else 0

variable [DecidableEq Q] [Fintype Q]

theorem table_run (x : Tree T) (q : Q) :
    D.table.run x q = if q = D.scan x then 1 else 0 := by
  induction x generalizing q with
  | leaf => rfl
  | unary t x ih =>
    rw [Automaton.run]
    simp only [ih,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  | split t x y ih jh =>
    rw [Automaton.run]
    simp only [ih,jh,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl

theorem table_value (x : Tree T) :
    D.table.value x = if D.final (D.scan x) then 1 else 0 := by
  rw [Automaton.value]
  simp only [table_run,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

end Machine
end IntervalSums.Flow.TreeGram

namespace IntervalSums.RankData.Adjacent
open Flow Flow.TreeGram Flow.TreeGram.Automaton

variable {n H D : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules B}
    (e : ℕ) (t : Fin (n+1)) (right missing : Bool) (p : ℕ → ℕ → Bool)

local notation "T" => Decor P X δ H D W

def initial (v : T) : State :=
  base missing p v.val.1.val.1.lo.val (v.val.1.val.1.hi.val+1)

def machine : Machine T State where
  leaf v := initial missing p v
  unary v a :=
    let s := v.val.1.val.1
    if s.level.val = e then initial missing p v
    else match v.val.1.val.2.1 with
    | .left => merge right t.val (s.hi.val+1) a (vacant missing)
    | .right => merge right t.val s.lo.val (vacant missing) a
    | _ => initial missing p v
  split v a b :=
    if v.val.1.val.1.level.val = e then initial missing p v
    else match v.val.1.val.2.1 with
    | .take i _ => merge right t.val (i.val+1) a b
    | _ => vacant missing
  final a := a.2.getD missing

private theorem scan_eq {s : Decorated.State n H D S B} {x : Flow.Tree T}
    (hx : (Decorated.grammar P X δ H D W).Valid s x) :
    (machine e t right missing p).scan x =
      inspect e t right missing p (Ordinary.erase (Decorated.forget x))
        s.1.level.val s.1.lo.val (s.1.hi.val+1) := by
  induction hx with
  | leaf => rfl
  | @unary v u he y hv ih =>
    rw [Machine.scan,ih]
    obtain ⟨⟨⟨⟨a,o,c⟩,ht⟩,b,r,q⟩,ex⟩ := v
    change Decorated.pair r q c = .unary u at he
    change Ordinary.Rule _ _ _ a o c at ht
    cases ht with
    | stop | split => cases he
    | step =>
      cases he
      simp only [machine,ite_self,Decorated.forget,Ordinary.erase,Decorated.base,
        Ordinary.move,inspect,Decorated.grammar,Decorated.src,Ordinary.src,initial]
    | left v h hl hr | right v h hl hr =>
      cases he
      simp only [machine,Decorated.forget,Ordinary.erase,Decorated.base,Ordinary.move,
        inspect,Decorated.grammar,Decorated.src,Ordinary.src,initial,h,hl,hr,Nat.add_sub_cancel]
  | @split v u w he y z hv hw ih jh =>
    rw [Machine.scan,ih,jh]
    obtain ⟨⟨⟨⟨a,o,c⟩,ht⟩,b,r,q⟩,ex⟩ := v
    change Decorated.pair r q c = .split u w at he
    change Ordinary.Rule _ _ _ a o c at ht
    cases ht with
    | stop | step | left | right => cases he
    | split i _ v w h h' hl hr hu hj =>
      cases he
      simp only [machine,Decorated.forget,Ordinary.erase,Decorated.base,Ordinary.move,
        inspect,Decorated.grammar,Decorated.src,Ordinary.src,initial,h,h',hl,hr,hu,hj,
        Fin.val_castSucc,Fin.val_succ,Nat.add_sub_cancel]

theorem machine_value {x : Flow.Tree T} {R : RankData n H}
    (hx : (Decorated.grammar P X δ H D W).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i) (he : e ≤ H+1) :
    (machine e t right missing p).table.value x =
      if next right missing (read R e missing p) (R.index e t) then 1 else 0 := by
  obtain ⟨_,_,hp,_,_⟩ := Decorated.decode hx
  have hc := R.canonical_root (hp.1.valid 0) hr
  have hh : (Decorated.src x.top).1.level.val = H+1 := hx.1.1.1
  have hl : (Decorated.src x.top).1.lo = 0 := hx.1.1.2.1
  have hu : (Decorated.src x.top).1.hi = Fin.last n := hx.1.1.2.2.1
  rw [Machine.table_value,scan_eq e t right missing p hx.2]
  dsimp only at hh hl hu
  simp only [Decorated.grammar,hh,hl,hu,Fin.val_zero,Fin.val_last]
  exact congrArg (fun b : Bool => if b then (1:ℚ) else 0)
    (root_eq e t right missing p hc he)

end IntervalSums.RankData.Adjacent
