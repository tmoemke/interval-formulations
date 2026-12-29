/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldPrice
public import IntervalSums.MachineGramCoords
public import IntervalSums.MachineSingleRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Indexing arbitrary score descriptions

Descriptions can repeat. The position in the address table gives
the unique name. The remaining fields are copied or evaluated from
the query named by the address, at the LP accuracy.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536
noncomputable section

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}

theorem numbers {Z : ι → Type} [∀ i, DecidableEq (Z i)] {zs : (i : ι) → Enumerate.Input (Z i)}
    {code : (i : ι) → Z i → Tape} (h : PT R x (fun i => table (code i) (zs i).data)) :
    PT R x (fun i => table (number (zs i)) (zs i).data) := by
  apply h.size.finRows.eq
  intro i
  unfold table
  congr 1
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp only [List.getElem_map,List.getElem_finRange,Catalog.fin,number]
  rw [List.Nodup.idxOf_getElem (zs i).nodup]
  rfl

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]

def F := p.d.modelPrices p.ε p.qs p.hn p.he p.h1

def address [DecidableEq Z] (z : Z) :=
  Frame.encode (number p.zs z) (Frame.encode (p.code z)
    (Frame.encode (ticks (p.F.level z)) (ScalePT.row p.F z)))

theorem address_inj [DecidableEq Z] : Function.Injective p.address :=
  fun _ _ h => number_inj p.zs (frame_inj h).1

def atLevel (w : Bool) (z : Z) := p.d.coords p.ε p.qs w (p.F.level z)

end Request

variable {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

theorem addressTable (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).address (p i).zs.data) := by
  have b := base_pt h
  have c := ScalarRaw.codes b
  have d := ScalarRaw.addresses b
  unfold ScalePT.addresses at d
  let ix := fun j : StepIndex (fun i => (p i).zs.data) => j.1
  have s := d.localInput
  have t := s.left
  unfold ScalePT.raw at t
  have g := s.right.comp (h.pull ix)
  have a := (ScalarRaw.queries (base_pt g)).ordAt t.left (fun j => (p (ix j)).key_inj)
  have f := plan g
  have k := f.scaleLevelTicks a
  exact (numbers c).zipTables (c.zipTables (d.tabulate _
    (k.pair (k.countNat.pair (t.right.left.pair ((f.scaleValue a).pair t.right.right))))))

theorem chart (h : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hz : PT R x (fun i => (p i).address (z i))) :
    Coordinates R x (fun i => (p i).atLevel (w i) (z i)) := by
  intro κ ix y j hy hj
  exact coordinate (hy.comp (h.pull ix)) (hy.comp (hw.pull ix))
    (hy.comp (hz.right.right.left.countNat.pull ix)) hj.countNat

omit [∀ i, DecidableEq (Z i)] in
theorem chartRoom (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input)) (s v : (i : ι) → TurnRead.Physical.Direct.Span (n i)) :
    Bound R (fun i => 2^(Literal.depth ((p i).atLevel (w i) (z i)) (s i) (v i)+1)) :=
  depth_bound (h := fun i => (p i).F.level (z i))
    (fun i => TurnRead.Physical.heights (p i).P (p i).model (p i).μ (hμ i) (w i))
    (fun i => (p i).d.coords_eq (p i).ε (p i).qs
      ((p i).d.matches (p i).ε (p i).qs (p i).hn (p i).he (p i).h1) (hμ i) (w i) _)
    (fun i => (p i).hn) (ScalarRaw.length (base_pt h)).count_bound

end
end IntervalSums.Machine.GramLP
