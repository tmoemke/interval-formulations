/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodePlacement
public import IntervalSums.BlockFold

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Detecting an upward crossing at a fixed tuple

At each candidate step the two physical cuts lie on opposite sides
of the proposed boundary. A common ancestor and the two dyadic residues
certify adjacency and the exact first meeting. The tuple interval must
contain the cut on the indicated arm.
-/
namespace IntervalSums.Signed.Gram.Rising
open Upper Upper.NamedKey Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

def Cross (d i j : ℕ) :=
  i % 2^d + 1 = 2^(d-1) ∧ j % 2^d = 2^(d-1) ∧ i / 2^d = j / 2^d

instance (d i j : ℕ) : Decidable (Cross d i j) := by unfold Cross; infer_instance

private theorem next_div (i b : ℕ) : i / b ≠ (i+1) / b ↔ b ∣ i+1 := by
  by_cases h : b ∣ i+1
  · rw [Nat.succ_div_of_dvd h]
    exact iff_of_true (Nat.ne_of_lt (Nat.lt_succ_self _)) h
  rw [Nat.succ_div_of_not_dvd h]
  exact iff_of_false (fun hn => hn rfl) h

theorem cross_iff {d i j : ℕ} (hd : 0 < d) :
    Cross d i j ↔ i+1 = j ∧ i / 2^d = j / 2^d ∧ ∀ s, s < d → i / 2^s ≠ j / 2^s := by
  have hi := Nat.mod_add_div i (2^d)
  have hj := Nat.mod_add_div j (2^d)
  constructor
  · rintro ⟨hl,hr,he⟩
    rw [he] at hi
    have hij : i+1 = j := by omega
    subst j
    refine ⟨rfl,he,?_⟩
    intro s hs
    apply (next_div _ _).mpr
    have hb : 2^(d-1) ∣ i+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow (2:ℕ) (Nat.sub_le d 1)),
        hr,Nat.mod_self]
    exact dvd_trans (Nat.pow_dvd_pow _ (by omega)) hb
  rintro ⟨rfl,he,hs⟩
  rw [he] at hi
  have h₁ := Nat.dvd_iff_mod_eq_zero.mp ((next_div i _).mp (hs (d-1) (by omega)))
  have h₂ : (i+1) % 2^d ≠ 0 := fun h =>
    (next_div i _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h) he
  have hr : (i+1) % 2^d = 2^(d-1) := by
    have h : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hd]
    rw [h,Nat.mod_mul,h₁,zero_add] at h₂ ⊢
    have hm := Nat.mod_lt ((i+1)/2^(d-1)) (by decide : 0 < 2)
    rcases (show (i+1)/2^(d-1) % 2 = 0 ∨ (i+1)/2^(d-1) % 2 = 1 by omega) with hz|ho
    · simp [hz] at h₂
    simp [ho]
  exact ⟨by omega,hr,he⟩

variable {n H m u x : ℕ} {X : RankData n H} (C : Cuts) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (1+d.val))

def orientation (b : Fin 16) : Fin 4 := ⟨b.val % 4,Nat.mod_lt _ (by decide)⟩
def side (b : Fin 16) := Arm.colors.symm (orientation b)

def left (n v : ℕ) : Fin (n+1) := ⟨min (v-1) n,Nat.lt_succ_of_le (min_le_right ..)⟩
def right (n v : ℕ) : Fin (n+1) := ⟨min v n,Nat.lt_succ_of_le (min_le_right ..)⟩

def tag : ShortHeader.Tag m := (d,⟨2 * Full.cap m - t.val,by omega⟩,orientation b)

def site : Source m := ⟨d,.inl t⟩
def edge := C.ref Cuts.colors b (site d t)
def valid (n H u : ℕ) : Prop :=
  b.val < 4 ∧ 0 < d.val ∧ t.val ≤ u ∧ u-t.val+d.val ≤ H+1 ∧
  0 < edge C b d t ∧ edge C b d t ≤ n ∧
  let z := if (side b).1 then right n (edge C b d t) else left n (edge C b d t)
  C.lo ≤ z.val ∧ z.val < C.hi

instance (n H u : ℕ) : Decidable (valid C b d t n H u) := by unfold valid; dsimp only; infer_instance

def active (X : RankData n H) (u : ℕ) :=
  valid C b d t n H u ∧
  Cross d.val (X.index (u-t.val) (left n (edge C b d t))) (X.index (u-t.val) (right n (edge C b d t)))

instance (X : RankData n H) (u : ℕ) : Decidable (active C b d t X u) := by
  unfold active
  infer_instance

def accept (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)
    (L R : Marks.Block) : Bool :=
  if (side b).2 then p (tag b d t) R.lo (R.hi+1) && q L.lo (L.hi+1)
  else p (tag b d t) L.lo (L.hi+1) && q R.lo (R.hi+1)

theorem locate {C : Cuts} (ok : C.Correct X m u x) (occ : x ∈ X.occupied u)
    (ha : active C b d t X u) :
    ∃ z, Cuts.pathIndex Cuts.colors X m u x z = (b,site d t) := by
  let L := left n (edge C b d t)
  let R := right n (edge C b d t)
  let i := X.index (u-t.val) L
  let j := X.index (u-t.val) R
  let c := side b
  obtain ⟨⟨hb,hd,ht,_,_,_,hz⟩,hc⟩ := ha
  obtain ⟨hij,he,hs⟩ := (cross_iff hd).mp hc
  change i+1 = j at hij
  have hh : u-t.val+t.val = u := Nat.sub_add_cancel ht
  have hn : (if c.1 then (i+1)/2^t.val else i/2^t.val) = x := by
    have hh' : X.index u (if c.1 then R else L) = x := by
      apply (X.mem_block occ _).mp
      rw [← ok.left,show (X.block u x).hi = C.hi-1 by rw [ok.right,Nat.add_sub_cancel]]
      exact ⟨hz.1,Nat.le_sub_one_of_lt hz.2⟩
    rw [hij]
    change (if c.1 then X.index (u-t.val) R / _ else X.index (u-t.val) L / _) = x
    rw [← X.index_add,← X.index_add,hh]
    split <;> rename_i h <;> simpa only [h,if_true,if_false] using! hh'
  let a : X.Arm m u x :=
    ⟨_,i,d,t.val,c.1,c.2,X.index_mem _ L,hij.symm ▸ X.index_mem (u-t.val) R,hh,
      by omega,fun s hs' => by rw [hij]; exact hs s hs',by rw [hij]; exact he,hn⟩
  refine ⟨.inl a,Prod.ext ?_ rfl⟩
  change Cuts.colors (Arm.colors c) = b
  rw [show Arm.colors c = orientation b from Arm.colors.apply_symm_apply _]
  exact Fin.ext (Nat.mod_eq_of_lt hb)


variable {C} (ok : C.Correct X m u x) (occ : x ∈ X.occupied u)
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)
    (hu : u ≤ H+1)

def outcome (C : Cuts) (X : RankData n H) (u : ℕ) :=
  if active C b d t X u then
    accept b d t p q
      (X.block (u-t.val) (X.index (u-t.val) (left n (edge C b d t))))
      (X.block (u-t.val) (X.index (u-t.val) (right n (edge C b d t))))
  else missing

local notation "slot" => site d t
local notation "value" => ((Cuts.allBlocks ok occ b slot).map fun a =>
  p a.tag a.source.lo (a.source.hi+1) && q a.target.lo (a.target.hi+1)).getD missing

private theorem orientation_at (c : Fin 4) : orientation (Cuts.colors c) = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

private theorem side_at (l r : Bool) : side (Cuts.colors (Arm.colors (l,r))) = (l,r) := by
  rw [side,orientation_at,Equiv.symm_apply_apply]

variable (a : X.Arm m u x)

local notation "ba" => Cuts.colors (Arm.colors (a.right,a.sourceRight))
local notation "ta" => (⟨a.t,by have := a.within; omega⟩ : Fin (1+a.k.val))

include hu in
private theorem at_arm :
    ((Cuts.allBlocks ok occ ba (site a.k ta)).map fun z =>
      p z.tag z.source.lo (z.source.hi+1) && q z.target.lo (z.target.hi+1)).getD missing =
      outcome ba a.k ta missing p q C X u := by
  let l := left n (edge C ba a.k ta)
  let r := right n (edge C ba a.k ta)
  have he : edge C ba a.k ta = (X.block a.h a.i).hi + 1 := Cuts.arm_ref Cuts.colors ok a
  have he' := he.trans (X.touch a.left_mem a.right_mem)
  have hb : edge C ba a.k ta ≤ n :=
    he'.le.trans ((X.block a.h (a.i+1)).nonempty.trans (X.block_hi ..))
  have hl : X.index a.h l = a.i := by
    apply (X.mem_block a.left_mem _).mp
    simp only [l,left,he,Nat.add_sub_cancel,min_eq_left (X.block_hi ..)]
    exact ⟨(X.block _ _).nonempty,le_rfl⟩
  have hr : X.index a.h r = a.i+1 := by
    apply (X.mem_block a.right_mem _).mp
    simp only [r,right,min_eq_left hb]
    rw [he']
    exact ⟨le_rfl,(X.block _ _).nonempty⟩
  have hh : u-a.t = a.h := by have := a.height; omega
  have hm : a.h + a.k.val ≤ H+1 := by
    have hu' : a.h ≤ H+1 := by omega
    by_contra! h
    exact a.separate (H+1-a.h) (by omega)
      ((X.to_root hu' a.left_mem).trans (X.to_root hu' a.right_mem).symm)
  have hv : valid C ba a.k ta n H u := by
    refine ⟨(Arm.colors _).isLt,a.distance_pos,by dsimp only; have := a.height; omega,by dsimp only; omega,
      by rw [he]; omega,hb,?_⟩
    rw [side_at]
    let z := if a.right then r else l
    have hz : X.index u z = x := by
      have hh' : X.index (a.h+a.t) z = x := by
        rw [X.index_add]
        unfold z
        rw [apply_ite (X.index a.h),hl,hr]
        split <;> rename_i h <;> simpa only [h,if_true,if_false] using! a.node
      rw [a.height] at hh'
      exact hh'
    have hh' := (X.mem_block occ z).mpr hz
    rw [ok.left,ok.right]
    exact ⟨hh'.1,Nat.lt_succ_of_le hh'.2⟩
  have ha : active C ba a.k ta X u := by
    refine ⟨hv,?_⟩
    change Cross a.k.val (X.index (u-a.t) l) (X.index (u-a.t) r)
    rw [hh,hl,hr]
    exact (cross_iff a.distance_pos).mpr ⟨rfl,a.meet,a.separate⟩
  have hp : Cuts.allBlocks ok occ ba (site a.k ta) =
      some (Cuts.pathBlock Cuts.colors ok (.inl a)) := Cuts.path_assigned ok occ (.inl a)
  rw [hp,Option.map_some,Option.getD_some,outcome,if_pos ha]
  change _ = accept ba a.k ta p q
    (X.block (u-a.t) (X.index (u-a.t) l)) (X.block (u-a.t) (X.index (u-a.t) r))
  rw [hh,hl,hr,accept,side_at,tag,orientation_at]
  change (p (a.k,⟨2 * Full.cap m - a.t,by omega⟩,Arm.colors (a.right,a.sourceRight))
    (if a.sourceRight then X.block a.h (a.i+1) else X.block a.h a.i).lo
      ((if a.sourceRight then X.block a.h (a.i+1) else X.block a.h a.i).hi+1) &&
    q (if a.sourceRight then X.block a.h a.i else X.block a.h (a.i+1)).lo
      ((if a.sourceRight then X.block a.h a.i else X.block a.h (a.i+1)).hi+1)) = _
  cases hs : a.sourceRight <;> rfl

include hu in
theorem outcome_eq : value = outcome b d t missing p q C X u := by
  by_cases h : ∃ z, Cuts.pathIndex Cuts.colors X m u x z = (b,slot)
  · obtain ⟨z,hz⟩ := h
    have hh : (Paths.slot Cuts.colors z).2 = (⟨d,.inl t⟩ : Route m) :=
      Route.injective (Prod.mk.inj hz).2
    cases z with
    | inr v =>
      have : some v.level = none := congrArg Route.level hh
      contradiction
    | inl a =>
      have he : Cuts.colors (Arm.colors (a.right,a.sourceRight)) = b := (Prod.mk.inj hz).1
      subst b
      have hd : a.k = d := congrArg Sigma.fst hh
      subst d
      have ht : (⟨a.t,by have := a.within; omega⟩ : Fin (1+a.k.val)) = t :=
        Sum.inl.inj (eq_of_heq (Sigma.mk.inj (show a.route = _ from hh)).2)
      subst t
      exact at_arm ok occ missing p q hu a
  have hn := mt (locate b d t ok occ) h
  have he : Cuts.allBlocks ok occ b slot = none := by
    rw [Cuts.allBlocks,Cuts.blocks,put_other _ _ _ _ (not_exists.mp h)]
    rfl
  rw [he,outcome,if_neg hn]
  rfl

end IntervalSums.Signed.Gram.Rising
