/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Geometry

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Patterns in coordinates relative to the meeting

The absolute rank of the meeting is unavailable in the grammar. Decode at
zero, discard invalid patterns there, and ask about relative occupancy.
In particular, the subtraction in the decoder at the first possible
left anchor need not commute with an arbitrary translation.
-/

namespace IntervalSums.Geometry
noncomputable section

def Label.add (z : Label) (v : ℕ) : Label := ⟨z.a+v,z.j+v,z.b+v,z.part⟩

@[simp] theorem Label.index_add (z : Label) (v : ℕ) (i : Fin 3) :
    (z.add v).index i = z.index i + v := by
  unfold Label.index Label.add
  split <;> simp only
  split <;> rfl

structure Allowed (k u : ℕ) (p : Fin 96) (z : Label) : Prop where
  valid : PatternIndex.Valid k z.a z.j z.b
  anc : z.parent k = u
  key : z.key k = p
  repeatLeft : z.part = .right → z.a = z.j
  repeatRight : z.part = .left → z.b = z.j

variable {k u : ℕ} {p : Fin 96} {z : Label}

theorem Allowed.decode (e : Allowed k u p z) : get k u p = z := by
  rw [← e.anc, ← e.key, get_label _ _ e.valid]

theorem Allowed.parent (e : Allowed k u p z) (i : Fin 3) :
    z.index i / 2^k = u := by
  unfold Label.index
  split
  · exact e.valid.joined.1.trans e.anc
  · split
    · exact e.anc
    · exact e.valid.joined.2.symm.trans e.anc

private theorem joined_add (k a j b u : ℕ) :
    Shift.Joined (a+u*2^k) (j+u*2^k) (b+u*2^k) k ↔ Shift.Joined a j b k := by
  simp only [Shift.Joined,Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.add_left_inj]

private theorem valid_add (k a j b u : ℕ) :
    PatternIndex.Valid k (a+u*2^k) (j+u*2^k) (b+u*2^k) ↔
      PatternIndex.Valid k a j b := by
  have hh : Shift.Joined (a+u*2^k) (j+u*2^k) (b+u*2^k) (k-1) ↔
      Shift.Joined a j b (k-1) := by
    obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 (Nat.sub_le k 1)
    rw [hv, Nat.mul_comm (2^(k-1)),← Nat.mul_assoc]
    exact joined_add _ _ _ _ _
  constructor
  · rintro ⟨_,_,_,_,hj,hf⟩
    exact ⟨by omega,by omega,by omega,by omega,(joined_add ..).mp hj, by rwa [hh] at hf⟩
  · rintro ⟨_,_,_,_,hj,hf⟩
    exact ⟨by omega,by omega,by omega,by omega,(joined_add ..).mpr hj, by rwa [hh]⟩

private theorem key_add (k u : ℕ) (z : Label) :
    (z.add (u*2^k)).key k = z.key k := by
  apply Fin.ext
  simp only [Label.key,Label.add,PatternIndex.code]
  unfold IntervalSums.PatternIndex.side
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  simp only [PatternIndex.splitAt,Nat.add_mul,Nat.add_sub_add_right]
  split <;> split <;> omega

theorem allowed_add (k u : ℕ) (p : Fin 96) (z : Label) :
    Allowed k u p (z.add (u*2^k)) ↔ Allowed k 0 p z := by
  have hp : (z.add (u*2^k)).parent k = u ↔ z.parent k = 0 := by
    simp [Label.parent,Label.add,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
  constructor
  · rintro ⟨hv,ha,hk,hl,hr⟩
    exact ⟨(valid_add ..).mp hv,hp.mp ha,(key_add ..).symm.trans hk,
      fun h => Nat.add_right_cancel (hl h),fun h => Nat.add_right_cancel (hr h)⟩
  · rintro ⟨hv,ha,hk,hl,hr⟩
    exact ⟨(valid_add ..).mpr hv,hp.mpr ha,(key_add ..).trans hk,
      fun h => congrArg (· + u*2^k) (hl h),fun h => congrArg (· + u*2^k) (hr h)⟩

theorem Allowed.relative (e : Allowed k u p z) :
    Allowed k 0 p (get k 0 p) ∧ (get k 0 p).add (u*2^k) = z := by
  let v := u*2^k
  let y : Label := ⟨z.a-v,z.j-v,z.b-v,z.part⟩
  have h (i : Fin 3) : v ≤ z.index i := by
    unfold v
    rw [← e.parent i]
    exact Nat.div_mul_le_self _ _
  have E : y.add (u*2^k) = z := by
    have ha : v ≤ z.a := h 0
    have hj : v ≤ z.j := h 1
    have hb : v ≤ z.b := h 2
    change y.add v = z
    simp [y,Label.add,Nat.sub_add_cancel ha,Nat.sub_add_cancel hj,Nat.sub_add_cancel hb]
  have eg := (allowed_add k u p y).mp (E.symm ▸ e)
  rw [eg.decode]
  exact ⟨eg,E⟩

variable {n H : ℕ} (X : RankData n H)

theorem eligible_relative (h k u : ℕ) (p : Fin 96) :
    Eligible X h k u p (get k u p) ↔ Allowed k 0 p (get k 0 p) ∧
      ∀ i, pick k 0 p i + u*2^k ∈ X.occupied h := by
  constructor
  · intro e
    have a : Allowed k u p (get k u p) :=
      ⟨e.valid,e.anc,e.key,e.repeatLeft,e.repeatRight⟩
    refine ⟨a.relative.1,fun i => ?_⟩
    unfold pick
    rw [← Label.index_add,a.relative.2]
    exact e.occupied i
  · rintro ⟨a,ho⟩
    have e := (allowed_add k u p _).mpr a
    rw [e.decode]
    refine ⟨e.valid,e.anc,e.key,e.repeatLeft,e.repeatRight,fun i => ?_⟩
    rw [Label.index_add]
    exact ho i

end
end IntervalSums.Geometry
