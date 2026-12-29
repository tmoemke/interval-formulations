/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSortedRows
public import IntervalSums.MachineDepProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the individual factors of the compact tag -/
namespace IntervalSums.Machine.Catalog
open Packets ListCode Words.Dimensions
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
variable {ι : Type} {R n m k i : ι → ℕ} {x : ι → Tape}

abbrev Axis (n : ι → ℕ) := StepIndex (fun u => List.finRange (n u))
def atAxis (n : ι → ℕ) (j : Axis n) := record (fun u => List.finRange (n u)) j
def below (x : ι → Tape) (n : ι → ℕ) (j : Axis n) :=
  Frame.encode (fin (atAxis n j)) (x j.1)

theorem tabPi {A : (u : ι) → Fin (n u) → Type}
    (v : (u : ι) → ∀ j, Enumeration (A u j)) (e : (u : ι) → ∀ j, A u j → Tape)
    (h : PT R x (fun u => ticks (n u)))
    (hp : ∀ u, 0 < (Enumeration.pi (v u)).entries.length)
    (hb : Bound R (fun u => (Enumeration.pi (v u)).entries.length))
    (body : PT (fun j : Axis n => R j.1) (below x n) (below x n) →
      Bound (fun j : Axis n => R j.1)
        (fun j => (v j.1 (atAxis n j)).entries.length) →
      PT (fun j : Axis n => R j.1) (below x n)
        (fun j => table (e j.1 (atAxis n j)) (v j.1 (atAxis n j)).entries)) :
    PT R x (fun u => table (vec (e u)) (Enumeration.pi (v u)).entries) := by
  apply pi_pt v e _ hp hb
  exact h.finRows.tabulate _ (body h.finRows.localInput
    ((hb.pull (fun j : Axis n => j.1)).mono (fun j => factor_le (v j.1) (hp j.1) _)))

theorem down {y : ι → Tape} (h : PT R x y)
    (z : PT (fun j : Axis n => R j.1) (below x n) (below x n)) :
    PT (fun j : Axis n => R j.1) (below x n) (fun j => y j.1) :=
  z.right.comp (h.pull (fun j : Axis n => j.1))

theorem cap_pt (hm : PT R x (fun u => ticks (m u))) :
    PT R x (fun u => ticks (Full.cap (m u))) :=
  tick_mul (a := fun _ => 2) (PT.const hm.input _) (tick_add hm (b := fun _ => 1) (PT.const hm.input _))

theorem half_pt (hk : PT R x (fun u => ticks (k u))) :
    PT R x (fun u => ticks (k u / 2)) :=
  (hk.countNat.divNat (b := fun _ => 2) (PT.const hk.input _)).ticksNat
    (hk.count_bound.mono (fun _ => Nat.div_le_self _ _))

theorem depth_pt (hm : PT R x (fun u => ticks (m u))) (hk : PT R x (fun u => ticks (k u))) :
    PT R x (fun u => ticks (m u - k u / 2 + 1)) :=
  tick_add (Words.Threshold.tick_sub hm (half_pt hk)) (b := fun _ => 1) (PT.const hm.input _)

theorem cells_pt (hm : PT R x (fun u => ticks (m u))) (hk : PT R x (fun u => ticks (k u)))
    (h2 : Bound R (fun u => 2^m u)) : PT R x (fun u => ticks (cells (m u) (k u))) := by
  have g := tick_add hk (b := fun _ => 1) (PT.const hm.input _)
  have f := (tick_mul g g).eq (z := fun u => ticks ((k u+1)^2)) (by simp [pow_two])
  exact tick_mul (a := fun _ => 2) (PT.const hm.input _) (tick_mul (hm.powTwo.ticksNat h2) f)

theorem row_pt (hm : PT R x (fun u => ticks (m u))) (hk : PT R x (fun u => ticks (k u)))
    (hi : PT R x (fun u => ticks (i u))) (h2 : Bound R (fun u => 2^m u))
    (hb : Bound R (fun u => (Enumerate.row (m u) (k u) (i u)).entries.length)) :
    PT R x (fun u => table sorted (Enumerate.row (m u) (k u) (i u)).entries) := by
  have t := (Words.Threshold.tick_sub hm (half_pt hk)).powTwo.divNat hi.powTwo
  have a := t.ticksNat (h2.mono (fun u => (Nat.div_le_self _ _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  exact rows_pt (cells_pt hm hk h2)
    (tick_add a (b := fun _ => 1) (PT.const hm.input _)) (by intro u; unfold cells; positivity) hb

end IntervalSums.Machine.Catalog
