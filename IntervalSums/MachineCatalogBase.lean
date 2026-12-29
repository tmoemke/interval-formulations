/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalogGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the ordinary part of each local rule -/
namespace IntervalSums.Machine.Catalog
open Enumerate Enumeration Words.Dimensions
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000
variable {ι : Type} {R n H D : ι → ℕ} {x : ι → Tape}
    {S A : ι → Type} {e : (i : ι) → S i → Tape} {f : (i : ι) → A i → Tape}
    {s : (i : ι) → Input (S i)} {a : (i : ι) → Input (A i)}

theorem states_pt (hd : ∀ i, 0 < D i)
    (hn : PT R x (fun u => ticks (n u))) (hh : PT R x (fun u => ticks (H u)))
    (h : PT R x (fun u => ticks (D u))) (hb : Bound R (fun u => 2^D u))
    (hs : PT R x (fun u => table (e u) (s u).data)) :
    PT R x (fun u => table (state (e u)) (states (n u) (H u) (hd u) (s u)).entries) := by
  have g := gaps_pt hd hh h hb
  have c := (tick_add hn (b := fun _ => 1) (PT.const h.input _)).finRows
  have l := (tick_add hh (b := fun _ => 2) (PT.const h.input _)).finRows
  have y := l.depProduct (c.depProduct (c.depProduct (hs.depProduct (hs.depProduct (g.depProduct g)))))
  exact y.eq (by intro u; simp only [states,Enumeration.map,table,List.map_map]; rfl)

theorem actions_pt (hn : PT R x (fun u => ticks (n u)))
    (ha : PT R x (fun u => table (f u) (a u).data)) :
    PT R x (fun u => table (action (f u)) (actions (n u) (a u)).entries) := by
  have g := (hn.finRows.depProduct ha).optionRows.optionRows.optionRows
  apply g.eq
  intro u
  simp only [actions,Enumeration.map,table,List.map_map]
  apply congrArg rows
  apply List.map_congr_left
  rintro (_|(_|(_|⟨_,_⟩))) _ <;> rfl

theorem branches_pt {b : (i : ι) → Enumeration (S i)}
    (hs : PT R x (fun u => table (e u) (b u).entries)) :
    PT R x (fun u => table (branch (e u)) (branches (b u)).entries) := by
  have g := (hs.depProduct hs.optionRows).optionRows
  apply g.eq
  intro u
  simp only [branches,Enumeration.map,table,List.map_map]
  apply congrArg rows
  apply List.map_congr_left
  rintro (_|⟨_,_|_⟩) _ <;> rfl

end IntervalSums.Machine.Catalog
