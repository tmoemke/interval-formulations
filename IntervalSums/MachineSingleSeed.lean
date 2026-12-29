/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating a single seed from a bound on the physical product -/
namespace IntervalSums.Machine.Yield
open Signed.Gram Upper GramLP Comparison.Pivot.Band

variable {ι : Type} {R m M : ι → ℕ} {x : ι → Tape}
    {d : (i : ι) → Fin (Full.cap (m i))} {small : Bool}

theorem Room.genSeed (hr : Room R m M small) (_hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hd : PT R x (fun i => ticks (d i).val)) :
    PT R x (fun i => table (GramLP.seeds (U (M i) (d i).val) (pos_U _ _)).code
      (GramLP.seeds (U (M i) (d i).val) (pos_U _ _)).input.data) := by
  apply (genSeeds (fun i => lt_of_lt_of_le (by decide : 1 < 10)
    ((Nat.le_add_left _ _).trans (Comparison.Pivot.Band.digits (M i) (d i).val))) (fun _ => pos_U _ _)
    (u_pt hM hd)).build
  apply hr.seeds.mono
  intro i
  let v := fun j : Fin (Full.cap (m i)) => GramLP.seeds (U (M i) j.val) (pos_U _ _)
  exact Catalog.factor_le (fun j => (v j).values) (Listing.pi_pos v) (d i)

end IntervalSums.Machine.Yield
