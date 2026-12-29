/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandSearch
public import IntervalSums.WindowGroup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Monotone proxy positions for a partial description

Each visible mark specifies its cell's bin interval and readout. Marks in
one cell use the same rule. Between cells both the intervals and their
readouts are ordered. The global search preserves this order for every
transcript, including transcripts on which a comparison fails.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests
noncomputable section

structure Ordered (x : Requests) (m : ℕ) (S : Finset (Fin x.size)) (p : Fin x.size → Rule d) : Prop where
  stop : ∀ i ∈ S, (p i).stop ≤ m
  pair : ∀ i ∈ S, ∀ j ∈ S, x.leftOf i j → p i = p j ∨
    (p i).stop < (p j).start ∧ (p i).read (p i).last ≤ (p j).read 0

variable {m d U a b s R n : ℕ} {hU : 0 < U} {x : Requests}
    {K S : Finset (Fin x.size)} {p : Fin x.size → Rule d}

theorem Rule.start_le (r : Rule d) : r.start ≤ r.stop :=
  Nat.le_add_right _ _

theorem Ordered.range (h : Ordered x m S p) (i) (hi : i ∈ S) :
    (p i).start ≤ (p i).stop ∧ (p i).stop ≤ m :=
  ⟨(p i).start_le,h.stop i hi⟩

theorem Ordered.mono (h : Ordered x m S p) (i) (hi : i ∈ S) (j) (hj : j ∈ S)
    (hij : x.leftOf i j) :
    (p i).start ≤ (p j).start ∧ (p i).stop ≤ (p j).stop := by
  rcases h.pair i hi j hj hij with he|⟨hs,_⟩
  · rw [he]
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨(p i).start_le.trans hs.le,hs.le.trans (p j).start_le⟩

theorem Ordered.restrict (h : Ordered x m S p) (hs : K ⊆ S) : Ordered x m K p :=
  ⟨fun i hi => h.stop i (hs hi),
   fun i hi j hj => h.pair i (hs hi) j (hs hj)⟩

theorem length_bound (p : Fin x.size → Rule d) (t : Seed U hU) (F : Scale x m a b s)
    (hK : K.card ≤ s) (z : Replies x.size (walks s b) U) (i) (hi : i ∈ x.kept K) :
    x.lengths 0 m (feed x p t z) i ≤ walks s b := by
  have hw := (search p t F K hK).budget z
  have hs := (single_le_sum (f := (search p t F K hK).lengths z)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw
  simpa only [search,selected,if_pos hi] using hs

theorem forced (p : Fin x.size → Rule d) (t : Seed U hU) (m : ℕ) (S : Finset (Fin x.size))
    (z : Replies x.size R U) (i) (_hi : i ∈ S)
    (r : Fin R) (_hr : r.val < x.lengths 0 m (feed x p t z) i) :
    let j := x.midpoint 0 m (feed x p t z) (i,r)
    (j < (p i).start → feed x p t z (i,r) j = false) ∧
    ((p i).stop ≤ j → feed x p t z (i,r) j = true) := by
  intro j
  constructor
  · intro hl
    simp [feed,Rule.answer,hl]
  · intro hu
    simp [feed,Rule.answer,hu,not_lt.mpr ((p i).start_le.trans hu)]

namespace Ordered

variable (h : Ordered x m (x.kept K) p) (t : Seed U hU) (F : Scale x m a b s)
    (hK : K.card ≤ s) (z : Replies x.size (walks s b) U)
include h F hK

theorem bounds (i) (hi : i ∈ x.kept K) :
    let f := feed x p t z
    let v := x.spanAt 0 m f i
    ((p i).start ≤ x.guess m f i ∧ x.guess m f i ≤ (p i).stop) ∧
      v.1 ≤ (p i).stop ∧ (p i).start ≤ v.2 :=
  x.window_bounds_on m (feed x p t z) (x.kept K) (fun j => (p j).start)
    (fun j => (p j).stop) (x.kept_closed K) h.range h.mono
    (length_bound p t F hK z) (forced p t m (x.kept K) z) i hi

theorem proxy_mono (i) (hi : i ∈ x.kept K) (j) (hj : j ∈ x.kept K) (hij : x.leftOf i j) :
    proxy x p t m z i ≤ proxy x p t m z j := by
  unfold proxy Rule.decode
  rcases h.pair i hi j hj hij with he|⟨_,hr⟩
  · rw [he]
    exact (p j).mono (Nat.sub_le_sub_right (x.guess_mono m _ i j hij) _)
  have he := (h.bounds t F hK z i hi).1.2
  rw [Rule.stop] at he
  exact ((p i).mono (Nat.sub_le_iff_le_add'.mpr he)).trans (hr.trans
    ((p j).mono (Nat.zero_le _)))

/-- When all retained occurrences of a rule have been enumerated, the
ancestors that narrow its interval occur in this same enumeration. -/
theorem group (e : Fin n ↪ Fin x.size) (r : Rule d) (hs : ∀ i, e i ∈ x.kept K)
    (hr : ∀ i, p (e i) = r)
    (hall : ∀ j ∈ x.kept K, p j = r → ∃ i, e i = j) (i : Fin n) :
    let f := feed x p t z
    let w := x.spanAt 0 m f (e i)
    (r.start ≤ x.guess m f (e i) ∧ x.guess m f (e i) ≤ r.start + r.last) ∧
    (w.1 ≤ r.start ∨ ∃ j, x.prior (e i) (e j) ∧ x.leftOf (e j) (e i) ∧
      w.1 = x.guess m f (e j)) ∧
    (r.start + r.last ≤ w.2 ∨ ∃ j, x.prior (e i) (e j) ∧ x.leftOf (e i) (e j) ∧
      w.2 = x.guess m f (e j)) := by
  refine x.group_bounds m (feed x p t z) (x.kept K) (fun j => (p j).start)
    (fun j => (p j).stop) (x.kept_closed K) h.range h.mono
    (length_bound p t F hK z) (forced p t m (x.kept K) z) e r.start r.last hs ?_ ?_ ?_ i
  · intro j
    simp [hr j, Rule.stop]
  · intro j k hk hkj
    rcases h.pair k hk (e j) (hs j) hkj with he|⟨hl,_⟩
    · exact Or.inl (hall k hk (he.trans (hr j)))
    rw [hr j] at hl
    exact Or.inr hl.le
  · intro j k hk hjk
    rcases h.pair (e j) (hs j) k hk hjk with he|⟨hu,_⟩
    · exact Or.inl (hall k hk (he.symm.trans (hr j)))
    rw [hr j] at hu
    exact Or.inr hu.le

end Ordered
end
end IntervalSums.Comparison.Pivot.Band
