/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMainTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Attaching the script record to a compressed frame -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

namespace PhysicalFrames
variable (b : PhysicalFrames R x p)
open ReaderData

def reassoc {A B C : Type} (l : Input ((A × B) × C)) : Input (A × B × C) where
  data := l.data.map (Equiv.prodAssoc A B C)
  nodup := l.nodup.map (Equiv.prodAssoc A B C).injective
  complete v := List.mem_map.mpr ⟨(Equiv.prodAssoc A B C).symm v, l.complete _,rfl⟩

def keyTriple {A B C : Type} (f : A × B → Tape) (g : C → Tape) (j : A × B × C) :=
  Frame.encode (f (j.1,j.2.1)) (g j.2.2)

theorem triple_inj {A B C : Type} {f : A × B → Tape} {g : C → Tape}
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (keyTriple f g) := by
  rintro ⟨s,e,v⟩ ⟨t,a,w⟩ h
  obtain ⟨u,r⟩ := ReaderData.frame_inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hf u)
  exact Prod.ext rfl (Prod.ext rfl (hg r))

theorem triple_pt {A B C : ι → Type} {l : (i : ι) → Input (A i × B i)}
    {u : (i : ι) → Input (C i)} {f : (i : ι) → A i × B i → Tape} {g : (i : ι) → C i → Tape}
    (hf : PT R x (fun i => table (f i) (l i).data)) (hg : PT R x (fun i => table (g i) (u i).data)) :
    PT R x (fun i => table (keyTriple (f i) (g i)) (reassoc (prodOrder (l i) (u i))).data) := by
  have r := hf.depProduct hg
  exact r.mapRows (f := fun i => keyTriple (f i) (g i))
    (fun _ => Equiv.prodAssoc _ _ _) r.localInput.left

def keys (i : ι) (j : CodedColumn (p i).physicalPlan) : Tape :=
  Frame.encode ((scripts (n i) (p i).m).code (j.1,j.2.1)) (b.inner i j.2.2)

theorem keys_inj (i : ι) : Function.Injective (b.keys i) :=
  triple_inj (scripts (n i) (p i).m).inj (b.inner_inj i)

def order (i : ι) : Input (CodedColumn (p i).physicalPlan) :=
  reassoc (prodOrder (scripts (n i) (p i).m).input (b.inside i))

theorem table_pt (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false) :
    PT R x (fun i => table (b.keys i) (b.order i).data) := by
  exact triple_pt (l := fun i => (scripts (n i) (p i).m).input) (u := b.inside)
    (listing_table (scripts_pt hn h hu hs)) (b.inner_pt hn h hu hs)

end PhysicalFrames
end
end IntervalSums.Machine.GramLP
