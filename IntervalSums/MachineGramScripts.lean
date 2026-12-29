/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramRequests
public import IntervalSums.MachineGramBudgetKeys

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the common seed and all endpoint scripts -/
namespace IntervalSums.Machine.GramLP
open Upper Upper.Uniform Listing Signed.Gram
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def pairAt {A B : Type} : (A → B × B) ≃ (A × Bool → B) where
  toFun := fun f z => if z.2 then (f z.1).2 else (f z.1).1
  invFun := fun g a => (g (a,false),g (a,true))
  left_inv := fun _ => rfl
  right_inv := fun _ => by funext z; rcases z with ⟨_,_|_⟩ <;> rfl

abbrev Replies (n m : ℕ) :=
  Location m 16 × Bool → Script (scale n m) (scale n m)

def replies (n m : ℕ) : Listing (Replies n m) :=
  let v := Probes.scripts (scale n m) (scale n m)
  ((v.prod v).grid (NamedKey.ExpandedPositions.width 16 m) (Full.cap m)).rename pairAt

def scripts (n m : ℕ) : Listing (ShortHeader.SeedAt n m × Replies n m) :=
  (seeds (scale n m) (zero_lt_one.trans (scale_gt n m))).prod (replies n m)

theorem replies_eq {n m : ℕ} (e : Replies n m) :
    (replies n m).code e =
      Catalog.vec (fun _ => Catalog.vec (fun _ => pairKey Probes.script Probes.script))
        (fun i j => (e ((i,j),false), e ((i,j),true))) := rfl

theorem scripts_count (n m : ℕ) :
    (scripts n m).count = Nat.card (Candidates.Scripts n m 16) := by
  rw [Listing.count_nat]
  exact Nat.card_congr
    (show (ShortHeader.SeedAt n m × Replies n m) ≃ Candidates.Scripts n m 16 from
      ⟨fun a => (a.1,a.2,()),fun b => (b.1,b.2.1),fun _ => rfl,fun _ => rfl⟩)

variable {ι : Type} {R n m : ι → ℕ} {x : ι → Machine.Tape}

theorem genReplies (hm : PT R x (fun i => ticks (m i)))
    (hu : PT R x (fun i => ticks (scale (n i) (m i)))) :
    Generates R x (fun i => replies (n i) (m i)) := by
  have v := Probes.genScripts (fun i => scale_gt (n i) (m i))
    (fun i => zero_lt_one.trans (scale_gt (n i) (m i))) hu hu.countNat
  have g := (v.prod v).grid (widths hm) (Catalog.cap_pt hm)
    (fun i => by unfold NamedKey.ExpandedPositions.width; positivity)
    (fun i => by unfold Full.cap; positivity)
  exact g.rename (fun _ => pairAt)

theorem genScripts (hm : PT R x (fun i => ticks (m i)))
    (hu : PT R x (fun i => ticks (scale (n i) (m i)))) :
    Generates R x (fun i => scripts (n i) (m i)) :=
  (genSeeds (fun i => scale_gt (n i) (m i))
    (fun i => zero_lt_one.trans (scale_gt (n i) (m i))) hu).prod (genReplies hm hu)

end
end IntervalSums.Machine.GramLP
