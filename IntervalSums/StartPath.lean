/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridOffers
public import IntervalSums.PathReading

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification path at the start of a target computation

At the target itself a singleton uses the depth-zero descending row.
A neighbor uses the returning arm on the target side of the crossing.
The slot is determined before the rank vector is known.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x : ℕ} {C : Cuts} {X : RankData n H} {L : ℕ} {B : Type}

def startSlot (k : Fin (Full.cap m)) (j : Role m) (a : Bool) : Fin 16 × Route m :=
  if j.2.1.val a = some true then (colors (Arm.colors (!a,a)),⟨k,.inl ⟨0,by omega⟩⟩)
  else (firstThree colors 0,⟨k,.inr 0⟩)

theorem startSlot_distance (k : Fin (Full.cap m)) (j : Role m) (a : Bool) :
    (startSlot k j a).2.1 = k := by unfold startSlot; split <;> rfl

theorem startSlot_level (k : Fin (Full.cap m)) (j : Role m) (a : Bool) (u : ℕ) :
    levelAt u (Route.source (startSlot k j a).2) = u := by
  unfold startSlot
  split <;> rfl

theorem startSlot_fits (k : Fin (Full.cap m)) (j : Role m) (a : Bool) :
    Placement.fits (startSlot k j a).2.1 (Route.level (startSlot k j a).2) := by
  unfold startSlot
  split
  · exact True.intro
  · exact Nat.zero_le _

private theorem full_of_slot (k : Fin (Full.cap m)) (j : Role m) (a : Bool)
    (turn : B → Fin (2^L)) (u : ℕ) (b : B) (s : Fin 16 × Route m) (hs : s = startSlot k j a)
    (hf : Placement.fits s.2.1 (Route.level s.2)) :
    (Placement.scopeAt turn u b _ _ hf).K = Finset.univ := by
  have aux (k : Fin (Full.cap m)) (i : Option (Fin (m+1))) (h : Placement.fits k i)
      (hi : i = none ∨ i = some 0) :
      (Placement.scopeAt turn u b k i h).K = Finset.univ := by
    rcases hi with rfl|rfl
    · rfl
    · exact MarkRoute.verification_start turn u (m-k.val/2) b
  apply aux
  rw [hs,startSlot]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem startSlot_full (k : Fin (Full.cap m)) (j : Role m) (a : Bool)
    (turn : B → Fin (2^L)) (u : ℕ) (b : B) :
    (Placement.scopeAt turn u b _ _ (startSlot_fits k j a)).K = Finset.univ :=
  full_of_slot k j a turn u b _ rfl (startSlot_fits k j a)

structure StartPath (r : Realized n H m u C) (k : Fin (Full.cap m)) (j : Role m)
    (a : Bool) (i : ℕ) (hi : i ∈ r.X.occupied (u+j.1.val))
    (he : indicates j.2.1 a i (r.x/2^j.1.val)) (z : r.X.Paths m u r.x) : Prop where
  slot : Paths.slot colors z = startSlot k j a
  distance : (Paths.slot colors z).2.1 = k
  level : levelAt u (Route.source (Paths.slot colors z).2) = u
  source : (pathBlock colors r.cuts z).source =
    (gridBlock r.cuts r.occ k j.1 i hi (near he) a).source
  target : (pathBlock colors r.cuts z).target =
    (gridBlock r.cuts r.occ k j.1 i hi (near he) a).target
  full : ∀ {L : ℕ} {B : Type} (turn : B → Fin (2^L)) (b : B),
    (Placement.scopeAt turn u b _ _ (Paths.fits colors z)).K = Finset.univ
  direction : pathDir (Paths.slot colors z) = if j.2.1.val a = some true then some a else none

private theorem start_of_blocks (r : Realized n H m u C) (k : Fin (Full.cap m))
    (j : Role m) (a : Bool) (hj : j.1.val = 0) (i : ℕ)
    (hi : i ∈ r.X.occupied (u+j.1.val)) (he : indicates j.2.1 a i (r.x/2^j.1.val))
    (z : r.X.Paths m u r.x) (hs : Paths.slot colors z = startSlot k j a)
    (hl : (pathBlock colors r.cuts z).source = r.X.block u i)
    (hr : (pathBlock colors r.cuts z).target = r.X.block u r.x)
    (hd : pathDir (Paths.slot colors z) = if j.2.1.val a = some true then some a else none) :
    StartPath r k j a i hi he z := by
  refine ⟨hs,by rw [hs,startSlot_distance],by rw [hs,startSlot_level],?_,?_,?_,hd⟩
  · change _ = r.X.block (u+j.1.val) i
    simpa [hj] using hl
  · change _ = r.X.block (u+j.1.val) (r.x/2^j.1.val)
    simpa [hj] using hr
  · exact fun turn b => full_of_slot k j a turn u b _ hs (Paths.fits colors z)

theorem start_path (r : Realized n H m u C) (k : Fin (Full.cap m)) (j : Role m)
    (a : Bool) (hj : j.1.val = 0) (i : ℕ)
    (hi : i ∈ r.X.occupied (u+j.1.val)) (he : indicates j.2.1 a i (r.x/2^j.1.val))
    (hk : i ≠ r.x → (∀ t, t < k.val → i/2^t ≠ r.x/2^t) ∧ i/2^k.val = r.x/2^k.val) :
    ∃ z : r.X.Paths m u r.x, StartPath r k j a i hi he z := by
  have hi₀ : i ∈ r.X.occupied u := by simpa [hj] using hi
  by_cases hn : j.2.1.val a = some true
  · cases a
    · have hix : i+1 = r.x := by simpa [indicates,hn,hj] using he
      obtain ⟨hs,hm⟩ := hk (by omega)
      rw [← hix] at hs hm
      let v : r.X.Arm m u r.x := ⟨u,i,k,0,true,false,hi₀,hix.symm ▸ r.occ,rfl,
        Nat.zero_le _,hs,hm,by simpa using hix⟩
      refine ⟨.inl v,start_of_blocks r k j false hj i hi he _ ?_ rfl ?_ ?_⟩
      · rw [startSlot,if_pos hn]; rfl
      · exact congrArg (r.X.block u) hix
      · rw [pathDir_arm,if_pos hn]
    · have hix : r.x+1 = i := by simpa [indicates,hn,hj] using he
      obtain ⟨hs,hm⟩ := hk (by omega)
      rw [← hix] at hs hm hi₀
      let v : r.X.Arm m u r.x := ⟨u,r.x,k,0,false,true,r.occ,hi₀,rfl,
        Nat.zero_le _,fun t ht => (hs t ht).symm,hm.symm,by simp⟩
      refine ⟨.inl v,start_of_blocks r k j true hj i hi he _ ?_ ?_ rfl ?_⟩
      · rw [startSlot,if_pos hn]; rfl
      · exact congrArg (r.X.block u) hix
      · rw [pathDir_arm,if_pos hn]
  · have hix : i = r.x := by simpa [indicates,hn,hj] using he
    let v : r.X.Down m u r.x := ⟨k,0,r.x,r.x,r.occ,Nat.zero_le _,by simp,r.occ,Or.inl rfl⟩
    obtain ⟨hs,ht⟩ := down_blocks r.cuts v
    refine ⟨.inr v,start_of_blocks r k j a hj i hi he _ ?_ ?_ ht ?_⟩
    · rw [startSlot,if_neg hn]
      change (firstThree colors v.color,v.route) = _
      rw [show v.color = 0 from if_pos rfl]
      rfl
    · rw [hix]
      exact hs
    · rw [pathDir_down,if_neg hn,if_pos (show v.target = v.source from rfl)]

end
end IntervalSums.RankData.Cuts
