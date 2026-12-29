/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleOpen

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Finite data for checking or routing a packet

Threshold functions of parent and child agree by index arithmetic.
We compare the remaining data on the key set only. No value outside
that set is needed to certify a match.
-/
namespace IntervalSums.Machine
open Packets

namespace ScalePT

theorem filter_sort (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    s.sort.filter (fun a => decide (p a)) = (s.filter p).sort := by
  apply (s.sortedLT_sort.pairwise.filter _).sortedLT.eq_of_mem_iff (s.filter p).sortedLT_sort
  intro i
  simp

def detail (g : Demand) (i : ℕ) := Frame.encode (field (g.z i)) (field (g.claimed i))

def packet (g : Demand) :=
  Frame.encode (field g.fuel) (Frame.encode (field g.start)
    (Frame.encode (table ticks g.keys.sort) (table (detail g) g.keys.sort)))

open Words.Lists.Input in
theorem packet_iff {g t : Demand} (hz : g.z = t.z) :
    g.Matches t ↔ g.grid = t.grid ∧ packet g = packet t := by
  constructor
  · intro hm
    refine ⟨hm.grid,?_⟩
    rw [packet,packet,hm.fuel,hm.start,← hm.keys]
    have h : table (detail g) g.keys.sort = table (detail t) g.keys.sort := by
      unfold table
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [detail,detail,hz,hm.claims _ (by simpa using hi)]
    rw [h]
  · rintro ⟨hg,hp⟩
    obtain ⟨hf,hp⟩ := frame_inj hp
    obtain ⟨hs,hp⟩ := frame_inj hp
    obtain ⟨hk,hd⟩ := frame_inj hp
    have inj : Function.Injective ticks := by
      intro a b h
      simpa only [length_ticks] using congrArg List.length h
    have eq := List.map_injective_iff.mpr inj (rows_injective hk)
    have hkeys : g.keys = t.keys := by
      ext i
      rw [← Finset.mem_sort (· ≤ ·),← Finset.mem_sort (· ≤ ·) (s := t.keys),eq]
    refine ⟨hz,hg,Codec.nat.injective hf,Codec.nat.injective hs,hkeys,?_⟩
    intro i hi
    rw [← hkeys] at hd
    have h := List.map_inj_left.mp (rows_injective hd) i (by simpa using hi)
    exact Codec.nat.injective (frame_inj h).2

end ScalePT

variable {ι : Type} {R e : ι → ℕ} {x : ι → Tape} {g t : ι → Demand}

theorem PT.packetMatch (h : PT R x (fun i => ScalePT.packet (g i)))
    (f : PT R x (fun i => ScalePT.packet (t i)))
    (hz : ∀ i, (g i).z = (t i).z)
    (grid : TestsPT R x (fun i => (g i).grid = (t i).grid)) :
    TestsPT R x (fun i => (g i).Matches (t i)) := by
  have b := (h.same f).decideBit.truth
  apply (grid.andBit b).iffBit
  intro i
  rw [beq_iff_eq,ScalePT.packet_iff (hz i)]

theorem PT.packetDown (b : ℕ) (h : PT R x (fun i => ScalePT.packet (g i)))
    (he : PT R x (fun i => ticks (e i))) :
    PT R x (fun i => ScalePT.packet ((g i).down (e i) b)) := by
  unfold ScalePT.packet at h
  have fuel := h.left.subNat (b := fun _ => 1) (PT.const h.input _)
  have shift : PT R x (fun _ => field b) := PT.const h.input _
  have start := h.right.left.addNat (shift.mulNat he.powTwo)
  have l := h.right.right.left.zipTables h.right.right.right
  let idx := fun j : StepIndex (fun i => (g i).keys.sort) => j.1
  have u := l.localInput
  have z := u.left.right
  unfold ScalePT.detail at z
  have inside := ((u.right.comp (start.pull idx)).ltNat z.left).decAnd
    (z.left.ltNat (u.right.comp ((start.addNat he.powTwo).pull idx)))
  have data := l.filterRows (fun i j => decide ((g i).start + b * 2^e i < (g i).z j ∧
    (g i).z j < (g i).start + b * 2^e i + 2^e i)) inside
  have keys := data.tabulate (fun _ => ticks) data.localInput.left.left
  have info := data.tabulate (fun i => ScalePT.detail (g i)) data.localInput.left.right
  apply (fuel.pair (start.pair (keys.pair info))).eq
  intro i
  rw [ScalePT.filter_sort]
  rfl

end IntervalSums.Machine
