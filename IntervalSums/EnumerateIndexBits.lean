/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateGridPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integer bounds for routing the verifier

Even on rejected labels all the offsets and threshold tests have small
bit lengths. A child restriction inherits the same budget.
-/
namespace IntervalSums.Enumerate
open Packets Geometry Protocol

variable {b n m k e d H : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

def indexBits (H m : ℕ) := H + 4 * Full.cap m + 4

theorem index_within {R : ℕ} (hR : 1024 ≤ R) (hb : b ≤ R) (hH : Within R H 50)
    (hm : m ≤ 20+b) : Within R (indexBits H m) 100 := by
  have hm' : Within R m 3 := hm.trans
    (Within.add (by omega) (Within.one (by omega : 20 ≤ R)) (Within.one hb))
  unfold indexBits Full.cap
  bound_poly

theorem pick_le (k : ℕ) (p : Fin 96) (i : Fin 3) : pick k 0 p i ≤ 2^(k+1) := by
  simp only [pick, Geometry.get, Label.index, PatternIndex.decode, PatternIndex.splitAt,
    Nat.zero_mul, Nat.zero_add, pow_succ]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le k 1)
  have := Nat.two_pow_pos (k-1)
  split_ifs <;> omega

theorem route_le (p : Fin 96) (i : Fin 3) {ν h : ℕ} (hν : ν ≤ 2^d) :
    Route.threshold h d (pick k 0 p i) ν ≤ 2^(k+2+h) ∧
    ν*2^h + 2^d ≤ 2^(d+h+1) := by
  have hw := Nat.mul_le_mul_right (2^h) hν
  have hd : 2^d ≤ 2^d*2^h := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos h)
  constructor
  · have hc := (Marks.ceilDiv_le_iff (Nat.two_pow_pos d)).mpr hw
    have hj := Nat.mul_le_mul_right (2^h) (pick_le k p i)
    have ht : 2^h ≤ 2^(k+1)*2^h := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    unfold Route.threshold
    rw [pow_add, pow_succ (2:ℕ) (k+1), Nat.mul_right_comm (_^_) 2]
    omega
  · rw [pow_succ, pow_add]
    omega

structure IndexWithin (B e q : ℕ) (g : Demand) : Prop where
  start : g.start + 2^e ≤ 2^B
  fuel : g.fuel ≤ B
  keys : ∀ ν ∈ g.keys, ν ≤ q
  threshold : ∀ ν ∈ g.keys, g.z ν ≤ 2^B

theorem IndexWithin.down {B q bit : ℕ} {g : Demand} (h : IndexWithin B (e+1) q g)
    (hb : bit ≤ 1) : IndexWithin B e q (g.down e bit) := by
  have hs : (g.down e bit).keys ⊆ g.keys := Finset.filter_subset _ _
  refine ⟨?_,(Nat.sub_le _ _).trans h.fuel,
    fun ν hν => h.keys ν (hs hν),fun ν hν => h.threshold ν (hs hν)⟩
  apply le_trans _ h.start
  change g.start + bit*2^e + 2^e ≤ _
  rw [pow_succ]
  have hw := Nat.mul_le_mul_right (2^e) hb
  omega

theorem Coordinates.request_index (C : Coordinates P L w) (u : Tag n m)
    (l : ℕ) (p : Fin 96) (i : Fin 3) (he : e ≤ H+1) (hl : live m e k d) :
    IndexWithin (indexBits H m) e (Full.resolution m k) (C.request u e l k d p i) ∧
    ∀ ν ≤ Full.resolution m k,
      ν*2^(e+d-k) + 2^(m-k/2) ≤ 2^indexBits H m := by
  have hk : ∀ ν ∈ (C.request u e l k d p i).keys, ν ≤ Full.resolution m k :=
    fun ν hν => Nat.le_of_lt_succ (Finset.mem_range.mp ((below ..) hν))
  unfold live Full.cap at hl
  have hm {a : ℕ} (ha : a ≤ H + 4*(2*(m+1))+4) : 2^a ≤ 2^indexBits H m :=
    Nat.pow_le_pow_right (by decide) ha
  refine ⟨⟨?_,?_,hk,?_⟩,?_⟩
  · have hb := Nat.mod_lt u.2.2.val (Nat.two_pow_pos d)
    apply le_trans _ (hm (a:=d+e) (by omega))
    change u.2.2.val % 2^d * 2^e + 2^e ≤ _
    rw [pow_add, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hb
  · change k+(m-k/2)-d ≤ _
    unfold indexBits Full.cap
    omega
  · intro ν hν
    have hu : ν ≤ 2^(m-k/2) := hk ν hν
    exact (route_le (k:=k) (h:=e+d-k) p i hu).1.trans (hm (by omega))
  · intro ν hν
    have hu : ν ≤ 2^(m-k/2) := hν
    exact (route_le (k:=k) (h:=e+d-k) p i hu).2.trans (hm (by omega))

end IntervalSums.Enumerate
