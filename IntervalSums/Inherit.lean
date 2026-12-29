/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Records

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Passing pending marks to a child

One extra turn increases the distance to the meeting by one and
preserves the meeting index. Filtering its pending list by the child's
open interval gives exactly the canonical list for that child.
-/
namespace IntervalSums.Packets

theorem inherit_index (δ a bit : ℕ) (hb : bit ≤ 1) :
    (2*a+bit) / 2^(δ+1) = a / 2^δ := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2*a+bit)/2 = a by omega]

theorem inherit_offset (e δ a bit : ℕ) (hb : bit ≤ 1) :
    offset e (δ+1) (2*a+bit) = offset (e+1) δ a + bit*2^e := by
  have hr : (2*a+bit) % 2^(δ+1) = 2*(a % 2^δ)+bit := by
    have hc := Nat.mod_add_div (2*a+bit) (2^(δ+1))
    have hp := Nat.mod_add_div a (2^δ)
    rw [inherit_index δ a bit hb, pow_succ' 2 δ, mul_assoc] at hc
    rw [pow_succ']
    omega
  rw [offset, offset, hr, pow_succ]
  ring

theorem inherit_pending (m k e δ a bit b : ℕ) (hb : bit ≤ 1) :
    pendingAt m k e (δ+1) (2*a+bit) b =
      Route.inside (Route.threshold (e+1+δ-k) (m-k/2) b)
        (pendingAt m k (e+1) δ a b) (offset e (δ+1) (2*a+bit)) (2^e) := by
  simp only [pendingAt, Nat.succ_ne_zero, if_false, show e+(δ+1) = e+1+δ by omega]
  split
  · rfl
  · rw [inherit_offset e δ a bit hb]
    apply (Route.nested ..).symm
    · exact Nat.le_add_right ..
    · rw [pow_succ]
      have h := Nat.mul_le_mul_right (2^e) hb
      rw [one_mul] at h
      omega

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

theorem inherit_records (e a bit k δ : ℕ) (hb : bit ≤ 1) :
    allRecords P L X w m e (2*a+bit) k (δ+1) = allRecords P L X w m (e+1) a k δ := by
  unfold allRecords
  rw [inherit_index δ a bit hb, show e+(δ+1) = e+1+δ by omega]

/-- The two separately packed tables agree on every mark passed down.
Both readers receive only the stored suffix of the actual index. -/
theorem inherit_read {e a bit : ℕ} (hb : bit ≤ 1) {c c' : Contents m}
    (hc : Stores (e+1) (Turns.memory (2*Full.cap m) a).val c
      (allRecords P L X w m (e+1) a))
    (hc' : Stores e (Turns.memory (2*Full.cap m) (2*a+bit)).val c'
      (allRecords P L X w m e (2*a+bit)))
    {k δ : ℕ} (hk : k < Full.cap m) (hd : δ+1 ≤ k+(m-k/2))
    (p : Fin 96) (i : Fin 3) (ν : ℕ)
    (hν : ν ∈ pendingAt m k e (δ+1) (2*a+bit) (Geometry.pick k 0 p i)) :
    read e (Turns.memory (2*Full.cap m) (2*a+bit)).val c' k (δ+1) p i ν =
      read (e+1) (Turns.memory (2*Full.cap m) a).val c k δ p i ν := by
  have hs : δ+1 ≤ 2*Full.cap m := by unfold Full.cap at hk ⊢; omega
  have hν' := hν
  rw [inherit_pending m k e δ a bit _ hb] at hν'
  rw [hc' k hk _ hd p i ν (by rw [suffix_pending _ _ _ _ _ _ _ hs]; exact hν),
    hc k hk δ (by omega) p i ν (by
      rw [suffix_pending _ _ _ _ _ _ _ (by omega)]
      exact (Finset.mem_filter.mp hν').1),
    inherit_records P L X w m e a bit k δ hb]

end IntervalSums.Packets
