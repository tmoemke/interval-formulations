/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalUnpack
public import IntervalSums.MachineSinglePanelKey
public import IntervalSums.MachineLPPi
public import IntervalSums.GramEnumeratePanel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Cells and local answers for bounded panels -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot.Band Anchor.Subdivision
open Catalog Single ReaderData Words.Dimensions Slice.Rational
open Enumerate (Input)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R n a D d f t : ι → ℕ} {x : ι → Machine.Tape}

def leafCodes (n f : ℕ) : Input (Record.LeafCode n f) :=
  prodOrder (Guess.wayOrder f)
    (prodOrder (finOrder (n+2)) (prodOrder (finOrder (n+2)) Listing.bits.input))

def leafCode (n f : ℕ) : Record.LeafCode n f → Machine.Tape :=
  pairKey (Guess.route f) (pairKey fin (pairKey fin (fun b => [b])))

def leaves (n D f : ℕ) : Input (LeafName n D f) :=
  image (leafCodes n f).data (fun v => some (Record.makeName D v)) (by
    intro b
    obtain ⟨v,rfl⟩ := Record.makeName_onto n D f b
    exact ⟨v,(leafCodes n f).complete _,rfl⟩)

theorem unpack_bits {b : (i : ι) → Fin (n i) → Bool}
    (h : PT R x (fun i => vec (fun _ z => [z]) (b i))) :
    PT R x (fun i => List.ofFn (b i)) := by
  unfold vec at h
  exact (h.collect (fun i j => [b i j]) h.localInput.left).eq (by
    intro i
    simp only [List.ofFn_eq_map]
    induction List.finRange (n i) with
    | nil => rfl
    | cons j l ih => simp [ih])

theorem leaves_pt (hn : PT R x (fun i => ticks (n i))) (hD : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hb : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table leaf (leaves (n i) (D i) (f i)).data) := by
  have g := (tick_add hn (b := fun _ => 2) (PT.const hn.input _)).finRows
  have l : PT R x (fun i => table (leafCode (n i) (f i)) (leafCodes (n i) (f i)).data) :=
    (Guess.paths_pt hf hb).depProduct
      (g.depProduct (g.depProduct (PT.const hn.input (table (fun b => [b]) Listing.bits.input.data))))
  unfold leaves
  apply image_pt l (fun _ => leaf_inj)
  intro κ ix v y _ hy hv
  have p := unpack_bits hv.left.right
  have h := fun b => mk_pt b (hy.comp (hn.pull ix)) (hy.comp (hD.pull ix))
    (hy.comp (hf.pull ix)) p hv.right.left hv.right.right.left
  exact (((hv.right.right.right.ite (h true) (h false))).pair (PT.const hy.input [])).eq
    (by intro i; simp only [Record.makeName]; cases (v i).2.2.2 <;> rfl)

end
end IntervalSums.Machine.Physical
