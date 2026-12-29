/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleTransform

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform tape time for scalar preprocessing

The first stage sorts and deduplicates once. The second stage reuses this
cache to transform the original list of scales in its original order, with
repetitions, and a list of contributions. The polynomial bound depends only
on the length of the initial tape, including the binary fields for the horizon
and the tolerance. It covers arbitrarily small positive rational tolerances.
-/
namespace IntervalSums.Machine
open Scale.Rational Enumerate

theorem PT.dataTable {ι : Type} {R n : ι → ℕ} {x : ι → Tape} {ε : ι → ℚ}
    {S A I Z : ι → Type}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    (d : (i : ι) → Data (P i)) (q : (i : ι) → Input (I i))
    (hn : PT R x (fun i => field (n i))) (he : PT R x (fun i => ratField (ε i)))
    (hy : PT R x (fun i => table (fun a => ratField ((d i).scale a)) (q i).data)) :
    PT R x (fun i => ScalePT.encode ((d i).table (ε i) (q i))) := by
  have ht : PT R x (fun i => table ratField ((q i).data.map (d i).scale)) :=
    hy.eq (fun i => by rw [table,table,List.map_map]; rfl)
  exact hn.prepareScale he ht

namespace ScalePT
open Multitape SumProgram

structure Request where
  n : ℕ
  ε : ℚ
  ys : List ℚ
  contributions : List ℚ

namespace Request

def input (v : Request) : Tape :=
  Frame.encode (field v.n) (Frame.encode (ratField v.ε)
    (Frame.encode (table ratField v.ys) (table ratField v.contributions)))

def cache (v : Request) := (Counted.start v.n v.ε v.ys).1

def prepared (v : Request) : Tape :=
  Frame.encode (encode v.cache) v.input

def output (v : Request) : Tape :=
  Frame.encode (encode v.cache) (Frame.encode (field (bits v.ε))
    (Frame.encode (field (depth v.ε)) (Frame.encode (ratField (v.ε / 2 / 8))
      (Frame.encode (table (entry v.cache) v.ys) (table (entry v.cache) v.contributions)))))

theorem prepare_pt : PT (fun v => v.input.length) input prepared := by
  have z : PT (fun v => v.input.length) input input := PT.id (Bound.base _)
  have a := z
  unfold input at a
  exact (a.left.startScale a.right.left a.right.right.left).pair z

theorem output_pt : PT (fun v => v.input.length) input output := by
  apply prepare_pt.comp
  have z := PT.id prepare_pt.output
  unfold prepared input at z
  have e := z.right.right.left
  have rows := z.right.right.right
  exact z.left.pair (e.scalarBits.pair (e.scalarDepth.pair (e.scalarDelta.pair
    ((z.left.scaleBatch rows.left).pair (z.left.scaleBatch rows.right)))))

end Request

theorem tapes :
    ∃ (p : Prog) (k : ℕ), ∀ v : Request,
      let tm := compile p.machine
      let src := setup (p.start, streams v.input [])
      let T := (v.input.length + 2)^k
      ∃ j ≤ T, ∃ q, tm.Halts j src (setup (q,streams v.output [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ v.input.length + 4*T + 4 := Request.output_pt.tapes

end ScalePT
end IntervalSums.Machine
