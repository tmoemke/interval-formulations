/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CertifiedRouting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Positive turn distances are exact meeting distances

At an occupied occurrence, the remembered turns determine the index
suffix at every inherited height. A positive lookup is a genuine record
strictly below the cap. The stopping bit then identifies the first
common ancestor of the block and its specified geometric neighbor.
-/
namespace IntervalSums.Shift

private theorem next_div_ne (x b : ℕ) : x / b ≠ (x + 1) / b ↔ b ∣ x + 1 := by
  by_cases h : b ∣ x + 1
  · rw [Nat.succ_div_of_dvd h]
    exact iff_of_true (Nat.ne_of_lt (Nat.lt_succ_self _)) h
  · rw [Nat.succ_div_of_not_dvd h]
    exact iff_of_false (fun hn => hn rfl) h

private theorem neighbor_boundary {x i : ℕ} {a : Bool}
    (hi : if a then x + 1 = i else i + 1 = x) (t : ℕ) :
    x / 2^t ≠ i / 2^t ↔ x % 2^t = mask a t := by
  cases a
  · change i + 1 = x at hi
    subst x
    rw [ne_comm,next_div_ne,Nat.dvd_iff_mod_eq_zero]
    rfl
  · change x + 1 = i at hi
    subst i
    rw [next_div_ne]
    exact (Nat.mod_eq_sub_iff (Nat.zero_lt_one) (Nat.two_pow_pos t)).symm

/-- A non-tail record gives the exact meeting, regardless of occupancy
of the other block. -/
theorem Records.neighbor_meet {H h K r d x i : ℕ} {a : Bool}
    (hr : Records H h K r a d) (hd : d < K) (hx : r / 2^h = x)
    (hi : if a then x + 1 = i else i + 1 = x) :
    x / 2^d = i / 2^d ∧ ∀ t, t < d → x / 2^t ≠ i / 2^t := by
  obtain ⟨_,_,_,pre,stop⟩ := hr
  rw [hx] at pre stop
  refine ⟨by_contra fun hn => (stop.resolve_left hd.ne) ((neighbor_boundary hi d).mp hn),?_⟩
  intro t ht he
  have hj : Joined x i i t := ⟨he,rfl⟩
  exact (neighbor_boundary hi (d-1)).mpr pre (hj.mono (by omega : t ≤ d-1)).1

end IntervalSums.Shift

namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical
noncomputable section

/-- Recover a record on the actual block from a positive lookup on
its low bits. The padded singleton has distance zero. -/
theorem lookup_positive_record {H m h x : ℕ} {a : Bool}
    (hp : 0 < (lookup H m h (Turns.memory _ x) a).val) :
    Shift.Records H h (Full.cap m) (x * 2^h) a
      (lookup H m h (Turns.memory _ x) a).val := by
  apply (Turns.records (lookup H m h (Turns.memory _ x) a).isLt.le H h (x * 2^h) a).mpr
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h)]
  unfold lookup at hp ⊢
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    rw [dif_neg h] at hp
    exact (Nat.lt_irrefl _ hp).elim

end
end IntervalSums.Upper.NamedKey.PatternRoles

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.PatternRoles
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (v : Choice P V k)
    (ω : AcceptedWord P × Fin (2^V.H)) (hv : here P V hε hε' v ω)
    (r : Node P V v m) (hX : r.X = shifted P V ω) (hk : m + Full.cap m ≤ k)

include hv hX hk

theorem ancestor_lookup (t : ℕ) (ht : t ≤ m) (a : Bool) :
    distances P V m v (level P V v + t) a =
      lookup V.H m (level P V v + t) (Turns.memory _ (r.x / 2^t)) a := by
  have hw : t + Full.cap m ≤ k := (Nat.add_le_add_right ht _).trans hk
  unfold distances distancesAt level
  rw [memory P V hε hε' v ω hv r hX,Nat.add_sub_cancel_left]
  exact congrArg (fun u => lookup V.H m ((src v).1.level.val + t) u a) (ancestor_memory hw r.x)

theorem ancestor_distance_meet (t : ℕ) (ht : t ≤ m) (a : Bool)
    (hp : 0 < (distances P V m v (level P V v + t) a).val) (i : ℕ)
    (hi : if a then r.x / 2^t + 1 = i else i + 1 = r.x / 2^t) :
    let d := (distances P V m v (level P V v + t) a).val
    r.x / 2^t / 2^d = i / 2^d ∧ ∀ s, s < d → r.x / 2^t / 2^s ≠ i / 2^s := by
  rw [ancestor_lookup P V hε hε' v ω hv r hX hk t ht a] at hp ⊢
  exact (lookup_positive_record hp).neighbor_meet (Fin.isLt _)
    (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hi

theorem distance_meet (a : Bool)
    (hp : 0 < (distances P V m v (level P V v) a).val) (i : ℕ)
    (hi : if a then r.x + 1 = i else i + 1 = r.x) :
    let d := (distances P V m v (level P V v) a).val
    r.x / 2^d = i / 2^d ∧ ∀ t, t < d → r.x / 2^t ≠ i / 2^t := by
  simpa only [Nat.add_zero,pow_zero,Nat.div_one] using
    ancestor_distance_meet P V hε hε' v ω hv r hX hk 0 (Nat.zero_le _) a hp i
      (by simpa only [pow_zero,Nat.div_one] using hi)

end
end IntervalSums.TurnRead.Physical
