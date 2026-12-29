/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalogBase
public import IntervalSums.MachineCatalogTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete scalar state and candidate lists in enumeration order -/
namespace IntervalSums.Machine.Catalog
open Enumerate
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
variable {ι : Type} {R n H D m : ι → ℕ} {x : ι → Tape}
    {S A : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → Input (S i)} {a : (i : ι) → Input (A i)}

theorem source_inj {S : Type} {n H D m : ℕ} {e : S → Tape} (h : Function.Injective e) :
    Function.Injective (source (n := n) (H := H) (D := D) (m := m) e) :=
  pair_inj (state_inj h) (opt_inj tag_inj)

theorem tables (hd : ∀ i, 0 < D i)
    (hn : PT R x (fun u => ticks (n u))) (hh : PT R x (fun u => ticks (H u)))
    (h : PT R x (fun u => ticks (D u))) (hm : PT R x (fun u => ticks (m u)))
    (hb : Bound R (fun u => 2^D u)) (hc : Bound R (fun u => 2^(2^m u)))
    (hs : PT R x (fun u => table (e u) (s u).data))
    (ha : PT R x (fun u => table (f u) (a u).data)) :
    PT R x (fun u => table (source (e u)) (sources (n u) (H u) (m u) (hd u) (s u)).entries) ∧
    PT R x (fun u => table (candidate (e u) (f u))
      (candidates (n u) (H u) (m u) (hd u) (s u) (a u)).entries) := by
  have v := states_pt hd hn hh h hb hs
  have t := (tags_pt hn hm hc).optionRows
  have r := actions_pt hn ha
  have b := branches_pt v
  exact ⟨v.depProduct t,(v.depProduct (r.depProduct b)).depProduct
    (t.depProduct (t.depProduct t))⟩

end IntervalSums.Machine.Catalog
