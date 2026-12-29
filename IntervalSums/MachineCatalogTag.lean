/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalogFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # All compact tags, from the length and precision alone -/
namespace IntervalSums.Machine.Catalog
open Packets Enumeration Words.Dimensions
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 240000
set_option maxRecDepth 4096
variable {ι : Type} {R n m : ι → ℕ} {x : ι → Tape}

theorem header_pt (hn : PT R x (fun u => ticks (n u))) :
    PT R x (fun u => table (header (n := n u)) (((fins (Packets.digits (n u))).prod bools).option.entries)) := by
  have g := ((PT.const hn.input (field 5)).mulNat hn.countNat).addNat
    (b := fun _ => 1) (PT.const hn.input _)
  have f := (tick_add g.tickClog (b := fun _ => 1) (PT.const hn.input _)).finRows
  have b : PT R x (fun _ => table (fun t => [t]) bools.entries) := PT.const hn.input _
  exact (f.depProduct b).optionRows

theorem headers_pt (hn : PT R x (fun u => ticks (n u))) (hm : PT R x (fun u => ticks (m u)))
    (hb : Bound R (fun u => (Enumerate.headers (n u) (m u)).entries.length)) :
    PT R x (fun u => table (headers (n := n u) (m := m u)) (Enumerate.headers (n u) (m u)).entries) := by
  let l := fun u => Full.cap (m u)
  let a := fun u => ((fins (Packets.digits (n u))).prod bools).option
  let b := fun u => pi (fun _ : Fin (2*l u) => a u)
  have h (u) : 0 < (b u).entries.length := (Bounded.pi (fun _ =>
    ((Bounded.fins (n := Packets.digits (n u)) (Nat.succ_pos _)).prod Bounded.bools).option)).pos
  have hh : Bound R (fun u => (pi (fun _ : Fin (l u) => b u)).entries.length) := hb
  have hl := cap_pt hm
  have hz := power_pt b (fun u => vec (n := 2*l u) (fun _ => header (n := n u))) hl
    (fun _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
    (fun u => (Enumerate.headers_bound (n u) (m u)).pos) hh (fun ht =>
      repeat_pt a (fun u => header (n := n u)) (header_pt hn)
        (tick_mul (a := fun _ => 2) (PT.const hm.input _) hl) h ht)
  exact hz

theorem tag_count (hn : Bound R n) (hb : Bound R (fun u => 2^(2^m u))) :
    Bound R (fun u => (Enumerate.tags (n u) (m u)).entries.length) := by
  apply ((hb.pow 165388).mul ((((hn.scale 5).inc 1).scale 4).pow 512)).mono
  intro u
  apply (Enumerate.tags_size _ _).1.trans
  rw [Compact.tagBound, Nat.mul_comm 165388, pow_mul]

theorem tags_pt (hn : PT R x (fun u => ticks (n u))) (hm : PT R x (fun u => ticks (m u)))
    (hb : Bound R (fun u => 2^(2^m u))) :
    PT R x (fun u => table (tag (n := n u) (m := m u)) (Enumerate.tags (n u) (m u)).entries) := by
  let a := fun u => Enumerate.contents (m u)
  let b := fun u => Enumerate.headers (n u) (m u)
  let c := fun u => fins (2^(2*Full.cap (m u)))
  have ht := tag_count hn.count_bound hb
  unfold Enumerate.tags at ht
  have ha (u) := Enumerate.contents_bound (m u)
  have hh (u) := Enumerate.headers_bound (n u) (m u)
  have hc (u) : (c u).Bounded 1 := Bounded.fins (Nat.two_pow_pos _)
  have h1 := leftLength (a := a) (b := fun u => (b u).prod (c u)) ht (fun u => ((hh u).prod (hc u)).pos)
  have h2 := rightLength (a := a) (b := fun u => (b u).prod (c u)) ht (fun u => (ha u).pos)
  have h3 := leftLength (a := b) (b := c) h2 (fun u => (hc u).pos)
  have h4 := rightLength (a := b) (b := c) h2 (fun u => (hh u).pos)
  have f := contents_pt hm (hb.mono (fun _ => Nat.lt_two_pow_self.le)) h1
  have g := headers_pt hn hm h3
  have hticks := tick_mul (a := fun _ => 2) (PT.const hm.input _) (cap_pt hm)
  have j := hticks.powTwo.ticksNat (h4.mono (by intro u; simp [c,fins]))
  unfold Enumerate.tags
  simp only [Enumeration.prod]
  exact f.depProduct (g.depProduct j.finRows)

theorem sorted_inj {s C : Nat} : Function.Injective (sorted (s := s) (C := C)) :=
  fun _ _ h => Subtype.ext (vec_inj (fun _ => fin_inj) h)

theorem tag_inj {n m : Nat} : Function.Injective (tag (n := n) (m := m)) := by
  have h : Function.Injective (family (m := m)) :=
    vec_inj (fun _ => pair_inj (vec_inj (fun _ => sorted_inj)) (vec_inj (fun _ => sorted_inj)))
  have g : Function.Injective (header (n := n)) :=
    opt_inj (pair_inj fin_inj (by intro a b; simp))
  exact pair_inj (vec_inj (fun _ => vec_inj (fun _ => h)))
    (pair_inj (vec_inj (fun _ => vec_inj (fun _ => g))) fin_inj)

end IntervalSums.Machine.Catalog
