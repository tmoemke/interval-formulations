/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Adjacency from two masks and one common ancestor

Each retained positive distance ends strictly below the truncation
cap. The stopping bit and lower turns therefore pin down the two
residues at the meeting distance. Comparing just those residues and
the common ancestor is equivalent to exact adjacency at the lower
level.
-/
namespace IntervalSums.Signed.Gram

open Upper.NamedKey.PatternRoles

def residue (d : ℕ) (a : Bool) : ℕ := if a then 2^(d-1)-1 else 2^(d-1)

theorem residue_eq {H h K x d : ℕ} {a : Bool}
    (hr : Shift.Records H h K (x * 2^h) a d) (hd : d < K) :
    x % 2^d = residue d a := by
  obtain ⟨hl,_,_,hp,hs⟩ := hr
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h)] at hp hs
  have he := hs.resolve_left hd.ne
  cases d with
  | zero => omega
  | succ i =>
    have hl := Nat.two_pow_pos i
    have hm := Nat.mod_lt (x / 2^i) (by decide : 0 < 2)
    rw [Nat.add_sub_cancel] at hp
    rw [pow_succ,Nat.mod_mul,hp] at he ⊢
    rcases (show x / 2^i % 2 = 0 ∨ x / 2^i % 2 = 1 by omega) with hb|hb <;>
      cases a <;> simp [residue,Shift.mask,hb,pow_succ] at he ⊢
    omega


theorem adjacent_iff {H h K x y d : ℕ} {a : Bool}
    (hr : Shift.Records H h K (x * 2^h) a d) (hd : d < K) :
    (if a then x+1 = y else y+1 = x) ↔
      y % 2^d = residue d (!a) ∧ x / 2^d = y / 2^d := by
  have he := residue_eq hr hd
  have hp := Nat.two_pow_pos (d-1)
  have hx := Nat.mod_add_div x (2^d)
  have hy := Nat.mod_add_div y (2^d)
  constructor
  · intro hxy
    have hu := (hr.neighbor_meet hd (Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hxy).1
    refine ⟨?_,hu⟩
    rw [hu] at hx
    cases a <;> simp [residue] at he hxy ⊢ <;> omega
  rintro ⟨hy',hu⟩
  rw [hu] at hx
  cases a <;> simp [residue] at he hy' ⊢ <;> omega

variable {H h m x y : ℕ} (d : Fin (Full.cap m)) (a : Bool)

theorem local_record :
    Shift.Records H h (Full.cap m) ((Turns.memory (Full.cap m) x).val * 2^h) a d.val ↔
      Shift.Records H h (Full.cap m) (x * 2^h) a d.val := by
  have he := Turns.records d.isLt.le H h (x * 2^h) a
  rw [Nat.mul_div_cancel x (Nat.two_pow_pos h)] at he
  exact he.symm

theorem adjacent_lookup_iff :
    (0 < d.val ∧ d.val / 2 < m ∧
      (if a then x+1 = y else y+1 = x) ∧ d = lookup H m h (Turns.memory _ x) a) ↔
    y % 2^d.val = residue d.val (!a) ∧
    (d.val / 2 < m ∧ Shift.Records H h (Full.cap m) (x * 2^h) a d.val) ∧
      x / 2^d.val = y / 2^d.val := by
  constructor
  · rintro ⟨hl,hm,ha,hd⟩
    have hu : Shift.Records H h (Full.cap m) (x * 2^h) a d.val := by
      rw [hd] at hl ⊢
      exact lookup_positive_record hl
    have he := (adjacent_iff hu d.isLt).mp ha
    exact ⟨he.1,⟨hm,hu⟩,he.2⟩
  rintro ⟨hs,⟨hm,hr⟩,he⟩
  have hh := lookup_record d hr
  rw [Nat.mul_div_cancel x (Nat.two_pow_pos h)] at hh
  exact ⟨hr.1,hm,(adjacent_iff hr d.isLt).mpr ⟨hs,he⟩,hh.symm⟩

end IntervalSums.Signed.Gram
