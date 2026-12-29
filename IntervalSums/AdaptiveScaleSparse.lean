/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleCode
public import Mathlib.Data.Rat.Floor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Updating a profile from sparse input

Each pair (r,w) contributes w to the first r positions of the oriented
child. The two orientations use opposite orders. Multiplicities are
natural numbers, not replicated lists. The update only visits lengths
present in the input, plus the endpoint. Thus the program need not
expand the positions even if their number is specified in binary.
-/
namespace IntervalSums.AdaptiveScale

variable {m n K W : ℕ}

def clip (a n : ℕ) (c : List ℕ) := c.map (fun r => min n (r-a))

def interval (a : ℕ) (h : a+m ≤ n) (i : Fin m) : Fin n :=
  ⟨a+i.val,by omega⟩

theorem interval_mono (a : ℕ) (h : a+m ≤ n) : Monotone (interval a h) :=
  fun _ _ hab => Nat.add_le_add_left hab a

theorem clip_read (a : ℕ) (c : List ℕ) (j : Fin m) :
    read (clip a m c) j.val = read c (a+j.val) := by
  rw [read,clip,List.filter_map,List.length_map,read]
  congr 1
  apply List.filter_congr
  intro r _
  simp only [Function.comp_apply,decide_eq_decide]
  omega

def Code.slice (c : Code) (a m n : ℕ) : Code :=
  ⟨clip a m c.left, clip (n-(a+m)) m c.right⟩

theorem Code.restrict {c : Code} {x : Profile n} (hc : c.represents K x)
    {a : ℕ} (h : a+m ≤ n) :
    (c.slice a m n).represents K (x.restrict (interval a h)) := by
  have bound (z : ℕ) (l : List ℕ) : ∀ r ∈ clip z m l, r ≤ m := by
    intro r hr
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact min_le_left _ _
  refine ⟨⟨by simp [slice,clip,hc.1.length],bound _ _,fun j => ?_⟩,
    ⟨by simp [slice,clip,hc.2.length],bound _ _,fun j => ?_⟩⟩
  · rw [slice,clip_read]
    exact hc.1.exact (interval a h j)
  · let t : Fin n := (interval a h j.rev).rev
    have ht : n-(a+m)+j.val = t.val := by simp only [t,Fin.val_rev,interval]; omega
    rw [slice,clip_read,ht,hc.2.exact]
    simp only [t,Function.comp_apply,Fin.rev_rev,Profile.restrict]

def mass {A : Type} [AddMonoid A] (l : List (ℕ × A)) (j : ℕ) : A :=
  (l.map (fun p => if j < p.1 then p.2 else 0)).sum

structure Side where
  old : List ℕ
  counts : List (ℕ × ℕ)
  extra : List (ℕ × ℚ)

def Side.value (v : Side) (L δ s t : ℚ) (j : ℕ) : ℕ :=
  pass L δ s t (read v.old j) (mass v.counts j) (mass v.extra j)

def Side.lengths (v : Side) := v.old ++ (v.counts.map Prod.fst ++ v.extra.map Prod.fst)

def Side.cuts (v : Side) (n : ℕ) : List ℕ := n :: v.lengths.map (min n)

def Side.send (v : Side) (n K : ℕ) (L δ s t : ℚ) :=
  encode K (v.value L δ s t) (v.cuts n)

theorem Side.complete (v : Side) (n : ℕ) (L δ s t : ℚ) :
    Complete n (v.value L δ s t) (v.cuts n) := by
  have bound (r) (hr : r ∈ v.cuts n) : r ≤ n := by
    rcases List.mem_cons.mp hr with rfl|hr
    · exact le_rfl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    exact min_le_left _ _
  refine ⟨bound,fun j hj => ?_⟩
  have he : ∃ r, r ∈ v.cuts n ∧ j < r := ⟨n,List.mem_cons_self,hj⟩
  let r := Nat.find he
  have hr : r ∈ v.cuts n ∧ j < r := Nat.find_spec he
  have hnr := bound r hr.1
  have hh (u) (hu : u ∈ v.lengths) : r-1 < u ↔ j < u := by
    refine ⟨fun _ => by omega,fun hj' => ?_⟩
    have hm : r ≤ min n u := Nat.find_min' he
      ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hu),by omega⟩
    omega
  have hz : read v.old (r-1) = read v.old j := by
    unfold read
    congr 1
    apply List.filter_congr
    intro k hk
    simp only [hh k (List.mem_append_left _ hk)]
  have heq {A : Type} [AddMonoid A] (l : List (ℕ × A))
      (hs : ∀ y ∈ l, y.1 ∈ v.lengths) : mass l (r-1) = mass l j := by
    apply congrArg List.sum
    exact List.map_congr_left (fun p hp => by simp only [hh p.1 (hs p hp)])
  have h1 := heq v.counts (fun y hy =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hy)))
  have h2 := heq v.extra (fun y hy =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hy)))
  exact ⟨r,hr.1,hr.2,by rw [value,value,hz,h1,h2]⟩

/-- Two lists of counted endpoints and two lists of exact contributions.
A constant on the whole interval is one term with length n. -/
structure Increment where
  left : List (ℕ × ℕ)
  right : List (ℕ × ℕ)
  minus : List (ℕ × ℚ)
  plus : List (ℕ × ℚ)

def Increment.agrees (i : Increment) (r : Reports n W) (d : Extra ℚ n) : Prop :=
  (∀ j : Fin n, mass i.left j.val = r.left j) ∧
  (∀ j : Fin n, mass i.right j.val = r.right j.rev) ∧
  (∀ j : Fin n, mass i.minus j.val = d.left j) ∧
  (∀ j : Fin n, mass i.plus j.val = d.right j.rev)

def update (n K : ℕ) (L δ s t : ℚ) (c : Code) (i : Increment) : Code :=
  ⟨(Side.mk c.left i.left i.minus).send n K L δ s t,
   (Side.mk c.right i.right i.plus).send n K L δ s t⟩

variable {L δ s t B : ℚ} {x : Profile n} {u : Fin n → ℚ}

theorem Branch.update_correct (h : Branch L δ W s x u) (hl : 0 < L)
    (hd : 0 < δ) (ht : 2*s ≤ t) (r : Reports n W) (d : Extra ℚ n)
    {c : Code} (hc : c.represents K x) {i : Increment} (hi : i.agrees r d)
    (hb : Fits δ t B (change L δ s t x r d)) :
    (update n ⌊B/δ⌋₊ L δ s t c i).represents ⌊B/δ⌋₊ (change L δ s t x r d) := by
  have hu := (h.step ht r d).positive
  have hm := (h.step ht r d).ordered hl hd
  refine ⟨encode_correct (Side.complete _ _ _ _ _ _) ?_ hm.1
      (fun j => height_le hd hu (hb.1 j)),
    encode_correct (Side.complete _ _ _ _ _ _) ?_
      (fun _ _ hij => hm.2 (Fin.rev_le_rev.mpr hij)) (fun j => height_le hd hu (hb.2 j.rev))⟩
  · intro j
    simp only [Side.value,change,hc.1.exact,hi.1,hi.2.2.1]
  · intro j
    simp only [Side.value,change,Function.comp_apply,hc.2.exact,hi.2.1,hi.2.2.2]

end IntervalSums.AdaptiveScale
