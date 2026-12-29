/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineListingDep
public import IntervalSums.MachineGramSeeds
public import IntervalSums.GramEnumerateFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The source roles and the physical seeds -/
namespace IntervalSums.Machine.GramLP
open Upper Upper.NamedKey Comparison.Pivot.Band Signed.Gram Single Catalog Listing
open Enumerate (Input)
open Words.Dimensions
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R n m M k : ι → ℕ} {x : ι → Machine.Tape}


def roles (m : ℕ) (j : Fin (Full.cap m)) : Input (RawRole m j) :=
  let v := (fins (m+1) (Nat.succ_pos _))
  sumOrder (fins (1+j.val) (by omega)).input (sumOrder v.input (v.prod v).input)

def role {m : ℕ} {j : Fin (Full.cap m)} : RawRole m j → Machine.Tape :=
  sumKey fin (sumKey fin (pairKey fin fin))

def sources (m : ℕ) : Input (Source m) :=
  ReaderData.sigmaOrder (fins (Full.cap m) (by unfold Full.cap; omega)).input (roles m)

def source {m : ℕ} : Source m → Machine.Tape := sigmaKey fin fun _ => role

theorem source_inj {m : ℕ} : Function.Injective (source (m := m)) :=
  sigma_inj fin_inj fun _ => sum_inj fin_inj (sum_inj fin_inj (pair_inj fin_inj fin_inj))

theorem roles_pt {j : (i : ι) → Fin (Full.cap (m i))}
    (hm : PT R x (fun i => ticks (m i))) (hj : PT R x (fun i => fin (j i))) :
    PT R x (fun i => table role (roles (m i) (j i)).data) := by
  let v := fun i => fins (m i+1) (Nat.succ_pos _)
  let w := fun i => fins (1+(j i).val) (by omega)
  have a : PT R x (fun i => table fin (v i).input.data) :=
    (tick_add hm (b := fun _ => 1) (PT.const hm.input _)).finRows
  have b : PT R x (fun i => table fin (w i).input.data) :=
    (tick_add (a := fun _ => 1) (PT.const hm.input _) hj).finRows
  exact sumRows b (sumRows a (qs := fun i => ((v i).prod (v i)).input) (a.depProduct a))

theorem sources_pt (hm : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => table source (sources (m i)).data) := by
  unfold sources source
  apply PT.sigmaNames (Catalog.cap_pt hm).finRows
  exact fun ix j y hy hj => roles_pt (hy.comp (hm.pull ix)) hj

def physical (m M : ℕ) : Listing (PhysicalSeeds m M) :=
  Listing.pi (fun j : Fin (Full.cap m) => seeds (Upper.U M j.val) (pos_U _ _))

theorem pow_ticks (a : ℕ) (h : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => ticks ((n i)^a)) := by
  induction a with
  | zero => simp only [pow_zero]; exact PT.const h.input _
  | succ a ih => simp only [pow_succ]; exact tick_mul ih h

theorem d_pt (hM : PT R x (fun i => ticks (M i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => ticks (Upper.D (M i) (k i))) :=
  tick_add (tick_add hM hk) (b := fun _ => 6) (PT.const hM.input _)

theorem u_pt (hM : PT R x (fun i => ticks (M i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => ticks (Upper.U (M i) (k i))) :=
  pow_ticks 6 (tick_add (d_pt hM hk) (b := fun _ => 10) (PT.const hM.input _))

theorem genPhysical (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i))) :
    Generates R x (fun i => physical (m i) (M i)) := by
  apply Listing.Generates.pi (Catalog.cap_pt hm)
  intro κ ix j y hy hj
  exact genSeeds (fun i => lt_of_lt_of_le (by decide : 1 < 10)
    ((Nat.le_add_left _ _).trans (Comparison.Pivot.Band.digits (M (ix i)) (j i).val))) (fun _ => pos_U _ _)
    (u_pt (hy.comp (hM.pull ix)) hj)

end
end IntervalSums.Machine.GramLP
