/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ShortHeaderSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Eight raw requests in a joint physical table

A raw answer names the source group, the distance and occurrence in
the allocation, a reference cut, the original pivot and its final cell
number. The descriptor belongs to the physical row. The eight slots are
shared by the tuple as a whole, including all its incident edges.
-/
namespace IntervalSums.Upper
open Classical Finset Mixed Lower Comparison.Pivot.Band
noncomputable section

/-- The three summands correspond to the three components of
`AllocationFamily.PhysicalAtDistance`. -/
abbrev RawRole (m : ℕ) (k : Fin (Full.cap m)) :=
  Fin (1+k.val) ⊕ Fin (m+1) ⊕ (Fin (m+1) × Fin (m+1))

namespace RawRole

variable {m P : ℕ} {k : Fin (Full.cap m)} {F : AllocationFamily m} {H : PhysicalHeaders m}

def allocation (F : AllocationFamily m) : RawRole m k → Allocation (m - k.val/2)
  | .inl i => F.up k i
  | .inr (.inl i) => F.verify k i
  | .inr (.inr (t,l)) => F.grid k t l

def header (H : PhysicalHeaders m) : RawRole m k → PhysicalHeader
  | .inl i => H.up k i
  | .inr (.inl i) => H.verify k i
  | .inr (.inr (t,l)) => H.grid k t l

/-- Select the actual row in the joint family at a given occurrence. -/
def row (R : F.PhysicalRows P H) (u : RawRole m k) :
    (allocation F u).PhysicalRow P k (header H u) := by
  rcases u with i | i | ⟨t,l⟩
  · exact (R k).1 i
  · exact (R k).2.1 i
  · exact (R k).2.2 t l

end RawRole

abbrev RawEntry (n m P r : ℕ) :=
  Σ k : Fin (Full.cap m), Fin r × RawRole m k × Fin (n+2) ×
    Fin (2^m) × Comparison.Number (Anchor.localBits (D P k))

abbrev RawKey (n m P r : ℕ) := Option (RawEntry n m P r)

namespace RawKey

abbrev Eight (n m P r : ℕ) := Fin 8 → RawKey n m P r

variable {n m P r : ℕ}

/-- The name is the preorder pivot of the original tree, before pruning. -/
def pivot (m : ℕ) (k : Fin (Full.cap m)) :
    Fin (perfect (m - k.val/2)).size ↪ Fin (2^m) :=
  let h : (perfect (m - k.val/2)).size ≤ 2^m := by
    rw [perfect_size]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

def ofPivot (k : Fin (Full.cap m)) (g : Fin r) (u : RawRole m k) (v : Fin (n+2))
    (i : Fin (perfect (m - k.val/2)).size) (y : Comparison.Number (Anchor.localBits (D P k))) :
    RawEntry n m P r := ⟨k,g,u,v,pivot m k i,y⟩

variable {F : AllocationFamily m} {H : PhysicalHeaders m}

/-- Ignore any code for an out-of-range or invisible pivot. Otherwise
recover its descriptor directly from the indicated physical row. -/
def descriptor (R : F.PhysicalRows P H) (x : RawEntry n m P r) :
    Option (LeafName (perfect (m - x.1.val/2)).size (D P x.1) (RawRole.header H x.2.2.1).f) :=
  let T := perfect (m - x.1.val/2)
  let a := RawRole.row R x.2.2.1
  let j := x.2.2.2.2.1.val
  if h : j < T.size then
    if hi : ⟨j,h⟩ ∈ T.kept a.1.val then some (a.2.1.val ⟨⟨j,h⟩,hi⟩) else none
  else none

theorem descriptor_ofPivot (R : F.PhysicalRows P H) (k : Fin (Full.cap m)) (g : Fin r)
    (u : RawRole m k) (v : Fin (n+2)) (i : Fin (perfect (m - k.val/2)).size)
    (y : Comparison.Number (Anchor.localBits (D P k)))
    (hi : i ∈ (perfect (m - k.val/2)).kept (RawRole.row R u).1.val) :
    descriptor R (ofPivot k g u v i y) = some ((RawRole.row R u).2.1.val ⟨i,hi⟩) := by
  simp only [descriptor,ofPivot,pivot,Function.Embedding.coeFn_mk,Fin.val_castLE]
  rw [dif_pos i.isLt,dif_pos hi]

/-- Order and repetitions in a tuple do not change its set of entries. -/
def entries (w : Eight n m P r) : Finset (RawEntry n m P r) :=
  univ.biUnion fun i => (w i).toFinset

theorem mem_entries (w : Eight n m P r) (x : RawEntry n m P r) :
    x ∈ entries w ↔ ∃ i, w i = some x := by
  simp [entries,Option.mem_def]

theorem card_entries (w : Eight n m P r) : (entries w).card ≤ 8 := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin 8, 1 := sum_le_sum fun i _ => by cases w i <;> simp
    _ = _ := by simp

/-- Every set within the single raw budget is representable, including
the empty set and all subsets of the union of incident requests. -/
theorem pack (J : Finset (RawEntry n m P r)) (hj : J.card ≤ 8) :
    ∃ w : Eight n m P r, entries w = J := by
  let w : Eight n m P r := fun i =>
    if h : i.val < J.card then some (J.equivFin.symm ⟨i.val,h⟩).val else none
  refine ⟨w,?_⟩
  ext x
  rw [mem_entries]
  constructor
  · rintro ⟨i,hi⟩
    unfold w at hi
    split at hi
    · exact (Option.some_inj.mp hi) ▸ (J.equivFin.symm _).property
    contradiction
  · intro hx
    let j := J.equivFin ⟨x,hx⟩
    refine ⟨j.castLE hj,?_⟩
    unfold w
    rw [dif_pos (show (j.castLE hj).val < J.card from j.isLt)]
    exact congrArg (fun y : J => some y.val) (J.equivFin.symm_apply_apply ⟨x,hx⟩)

/-- Delete unrequested entries without moving the surviving slots. -/
def restrict (w : Eight n m P r) (J : Finset (RawEntry n m P r)) : Eight n m P r :=
  fun i => (w i).filter fun x => decide (x ∈ J)

theorem entries_restrict (w : Eight n m P r) (J : Finset (RawEntry n m P r)) :
    entries (restrict w J) = entries w ∩ J := by
  ext x
  simp only [mem_inter,mem_entries,restrict,Option.filter_eq_some_iff,decide_eq_true_eq,
    exists_and_right]

private theorem role_bound (k : Fin (Full.cap m)) :
    Fintype.card (RawRole m k) ≤ 2^(Full.cap m + 2) := by
  simp only [RawRole,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have hk := k.isLt
  have hh : Full.cap m ≤ 2^Full.cap m := Nat.lt_two_pow_self.le
  have hm : (m+1)*(m+1) ≤ 2^Full.cap m := by
    rw [Full.cap,two_mul,pow_add]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
  have h : m+1 ≤ Full.cap m := by unfold Full.cap; omega
  rw [pow_add]
  omega

private theorem depth_le (P : ℕ) (k : Fin (Full.cap m)) :
    Anchor.localBits (D P k) ≤ Anchor.localBits (P + Full.cap m + 10) := by
  have h : D P k ≤ P + Full.cap m + 10 := by unfold D; omega
  apply Nat.clog_mono_right
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left h 4) _).trans
    (Nat.pow_le_pow_right (by positivity) h)

/-- A bound in bits for a single optional entry. -/
def bits (n m P r : ℕ) :=
  Full.cap m + (r + (Full.cap m + 2 + (Nat.clog 2 (n+2) +
    (m + Anchor.localBits (P + Full.cap m + 10))))) + 1

theorem count (n m P r : ℕ) :
    Fintype.card (RawKey n m P r) ≤ 2^bits n m P r := by
  let cost := r + (Full.cap m + 2 + (Nat.clog 2 (n+2) +
    (m + Anchor.localBits (P + Full.cap m + 10))))
  have h (k : Fin (Full.cap m)) :
      Fintype.card (Fin r × RawRole m k × Fin (n+2) ×
        Fin (2^m) × Comparison.Number (Anchor.localBits (D P k))) ≤ 2^cost := by
    simp only [Fintype.card_prod,Comparison.Number,Fintype.card_fin]
    unfold cost
    rw [pow_add,pow_add _ (Full.cap m + 2),pow_add _ (Nat.clog 2 (n+2)),pow_add _ m]
    exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul (role_bound k)
      (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _)
        (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by decide) (depth_le P k)))))
  have he : Fintype.card (RawEntry n m P r) ≤ 2^(Full.cap m + cost) := by
    rw [Fintype.card_sigma]
    apply (sum_le_card_nsmul _ _ _ (fun k _ => h k)).trans
    rw [smul_eq_mul,card_univ,Fintype.card_fin,pow_add _ (Full.cap m) cost]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  rw [Fintype.card_option]
  exact (Nat.add_le_add_right he 1).trans
    (Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)))

theorem eight_count (n m P r : ℕ) :
    Fintype.card (Eight n m P r) ≤ 2^(bits n m P r * 8) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (count n m P r) 8

private theorem depth_bound (P m : ℕ) :
    (Anchor.localBits (P + Full.cap m + 10) : ℝ) ≤ 4 * raw P m + 1 := by
  have h := clog_le (n := ((P + Full.cap m + 10)^4)^(P + Full.cap m + 10))
    (by positivity)
  unfold Anchor.localBits raw
  apply h.trans
  push_cast
  rw [log_pow,log_pow]
  push_cast
  exact le_of_eq (by ring)

theorem bits_bound {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P r : ℕ) :
    (bits n m P r : ℝ) ≤ ((r+13 : ℕ) : ℝ) * (logTwo N + raw P m) := by
  have hi := input_log hn hN
  have hd := input_bound hn hN
  unfold U₀ at hd
  push_cast at hd
  have hh : 1 ≤ logTwo (P + Full.cap m + 10 : ℝ) :=
    log_two.symm.le.trans (log_mono (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) (Full.cap m)]))
  have hr : (P + Full.cap m + 10 : ℝ) ≤ raw P m := le_mul_of_one_le_right (by positivity) hh
  have hr' : 0 ≤ raw P m := le_trans (by positivity) hr
  have hk := cap_cast m
  have hrr := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) r) (hi.trans
    (le_add_of_nonneg_right hr'))
  unfold bits
  push_cast
  linarith [depth_bound P m,Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) m]

theorem allowance {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P r : ℕ) :
    (Nat.card (Eight n m P r) : ℝ) ≤
      (2:ℝ)^((((r+13)*8 : ℕ) : ℝ) * (logTwo N + raw P m)) := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le (α := ℝ) |>.mpr (eight_count n m P r)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm _ ((8:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_right (bits_bound hn hN m P r) (by positivity)

/-- Charge eight entries just once, independently of the number of groups
or roles used in the header family. -/
theorem combined {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P r b : ℕ) :
    (Nat.card (ShortHeader.Family n m P r × Eight n m P r) : ℝ) ≤
      (2:ℝ)^(((208*r+(r+13)*8 : ℕ) : ℝ) * (logTwo N + overhead P m b)) := by
  have hr : raw P m ≤ overhead P m b := by
    have hs : 0 ≤ seeds P m := sum_nonneg fun _ _ => sq_nonneg _
    have hh : 0 ≤ headers P m := by unfold headers; positivity
    have he : 0 ≤ extras m b := by unfold extras; positivity
    unfold overhead
    linarith
  rw [Nat.card_prod,Nat.cast_mul,Nat.cast_add,add_mul,Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul (ShortHeader.allowance hn hN m P r b) ((allowance hn hN m P r).trans ?_)
    (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (add_le_add_right hr _) (by positivity))

abbrev Index (n m P r : ℕ) :=
  (ShortHeader.Family n m P r × Eight n m P r) × PhysicalSeeds m P

/-- Count a polynomial in the joint family of headers, raw keys, seeds and
physical rows. The allocation and physical naming parameters may depend
on the entire joint index. -/
theorem size (a r e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : Index n (height a Q) (moment p n Q) r → AllocationFamily (height a Q))
        (H : Index n (height a Q) (moment p n Q) r → PhysicalHeaders (height a Q)),
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := physical_size a 0 (208*r+(r+13)*8) e
  exact ⟨C,fun p n N Q hn hN hQ h =>
    hC p n N Q hn hN hQ h _ (combined hn hN _ _ r 0)⟩

end RawKey
end
end IntervalSums.Upper
