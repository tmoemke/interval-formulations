/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramMass
public import IntervalSums.MachineLPPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Coordinates at arbitrary level and cut from a raw request -/
namespace IntervalSums.Machine.GramLP
variable {ι : Type} {R n h t : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {u : (i : ι) → I i} {w : ι → Bool}

theorem entries (a : PT R x (fun i => (p i).input)) :
    PT R x (fun i => table (p i).entry (p i).qs.data) := by
  have v := levels a
  unfold assoc at v
  have z := v.localInput
  have b := v.tabulate (fun i u => ticks ((p i).d.level (p i).ε (p i).qs u)) z.left.right
  exact b.zipTables a.right.left

theorem namedEntries (a : PT R x (fun i => (p i).input)) :
    PT R x (fun i => assoc (p i).key (p i).entry (p i).qs.data) := by
  have v := levels a
  unfold assoc at v
  have z := v.localInput
  have b := v.tabulate (fun i => (p i).key) z.left.left
  exact b.zipTables (entries a)

theorem queryData (a : PT R x (fun i => (p i).input)) (b : PT R x (fun i => (p i).key (u i))) :
    PT R x (fun i => (p i).entry (u i)) :=
  (namedEntries a).ordAt b (fun i => (p i).key_inj)

theorem coordinate [∀ i, Fintype (I i)] (a : PT R x (fun i => (p i).input))
    (hw : PT R x (fun i => [w i])) (hh : PT R x (fun i => field (h i)))
    (ht : PT R x (fun i => field (t i))) :
    PT R x (fun i => ratField ((p i).d.coords (p i).ε (p i).qs (w i) (h i) (t i))) :=
  eval_pt (entries a) (ScalarRaw.horizon (base_pt a)) hw hh ht

end IntervalSums.Machine.GramLP
