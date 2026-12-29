/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveBatchPT
public import IntervalSums.AdaptiveScaleTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 12 on four tapes
All input numbers are binary. In particular neither the padded height nor
a unary representation of the insertion count is required from the caller.
-/
namespace IntervalSums.Adaptive
open Machine AdaptiveScale

def height (n : ℕ) := Nat.clog 2 n
def padded (n : ℕ) : Cell := ⟨1,2^height n⟩
theorem padded_fit (n : ℕ) : (padded n).Fits (height n) := by
  simp [padded,Cell.Fits,Nat.add_comm]
theorem padded_sub (n : ℕ) : Cell.Sub ⟨1,n⟩ (padded n) :=
  ⟨le_rfl,Nat.le_pow_clog (by decide) _⟩

theorem padded_pt {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    (hn : PT R x (fun i => field (n i))) : PT R x (fun i => (padded (n i)).code) :=
  (PT.const hn.input (field 1)).append hn.tickClog.powTwo

structure Probe where
  n : ℕ
  z : ℕ
  v : View

namespace Probe
def input (p : Probe) := field p.n ++ (field p.z ++ p.v.code)
def report (p : Probe) (d u : Bool) := p.v.read (padded p.n) d u p.z
def output (p : Probe) :=
  field (p.report true false) ++ (field (p.report true true) ++
    (field (p.report false false) ++ field (p.report false true)))
theorem pt : PT (fun p => p.input.length) input output := by
  have g : PT (fun p => p.input.length) input input := PT.id (Bound.base _)
  have f (d u : Bool) : PT (fun p => p.input.length) input (fun p => field (p.report d u)) :=
    View.read_pt d u g.afterNat.afterNat (padded_pt g.firstNat) g.afterNat.firstNat
  exact (f true false).append ((f true true).append ((f false false).append (f false true)))

theorem tapes : Tapes (fun p => p.input.length) input output := pt.tapes
end Probe

structure Split where
  n : ℕ
  j : ℕ
  K : Cell
  v : View

namespace Split
def input (p : Split) :=
  field p.n ++ (field p.j ++ Frame.encode p.K.code p.v.code)
def output (p : Split) := (p.v.openAt (padded p.n) p.K p.j).code
theorem pt : PT (fun p => p.input.length) input output := by
  have g : PT (fun p => p.input.length) input input := PT.id (Bound.base _)
  have v := g.afterNat.afterNat
  exact View.open_pt v.right (padded_pt g.firstNat) v.left g.afterNat.firstNat
theorem tapes : Tapes (fun p => p.input.length) input output := pt.tapes
end Split

structure Insert where
  n : ℕ
  C : ℕ
  j : ℕ
  k : ℕ
  I : Cell
  w : Batch

namespace Insert
def input (p : Insert) :=
  field p.n ++ (field p.C ++ (field p.j ++ (field p.k ++ Frame.encode p.I.code p.w.code)))
def output (p : Insert) := (p.w.send (padded p.n) p.C (height p.n) p.j p.I p.k).code
theorem pt : PT (fun p => p.input.length) input output := by
  have g : PT (fun p => p.input.length) input input := PT.id (Bound.base _)
  have v := g.afterNat.afterNat
  have u := v.afterNat.afterNat
  exact Batch.send_pt u.right (padded_pt g.firstNat) g.afterNat.firstNat g.firstNat.tickClog
    v.firstNat u.left v.afterNat.firstNat
theorem tapes : Tapes (fun p => p.input.length) input output := pt.tapes
end Insert

theorem tapes :
    Tapes (fun p => p.input.length) Probe.input Probe.output ∧
    Tapes (fun p => p.input.length) Split.input Split.output ∧
    Tapes (fun p => p.input.length) Insert.input Insert.output :=
  ⟨Probe.tapes,Split.tapes,Insert.tapes⟩

end IntervalSums.Adaptive
