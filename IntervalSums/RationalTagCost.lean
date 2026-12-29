/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalCheckCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing finite annotations

Even a comparison that reaches every padded mark visits only a
polynomial number of entries. Function equality is decided by
pointwise tests on the finite domains of the fields.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol

variable {n m k i : ℕ}

def sameRow (x y : Row m k i) : Meter Bool :=
  every univ fun j => (decide (x.val j = y.val j),4)

theorem sameRow_iff (x y : Row m k i) : (sameRow x y).1 = true ↔ x = y := by
  simp only [sameRow,every_iff,mem_univ,forall_const,decide_eq_true_eq]
  exact ⟨fun h => Subtype.ext (funext h),fun h _ => by rw [h]⟩

theorem sameRow_le (x y : Row m k i) : (sameRow x y).2 ≤ loop (width m) 4 := by
  apply (fin_le _ (b := 4) fun _ => le_rfl).trans
  have ht : len m k i ≤ width m :=
    (Nat.succ_le_succ (Nat.div_le_self _ _)).trans (marks_le m k)
  exact Nat.succ_le_succ (Nat.mul_le_mul_right _ ht)

def sameFamily (x y : Family m) : Meter Bool :=
  every univ fun k =>
    let a := every univ fun i => sameRow ((x k).1 i) ((y k).1 i)
    let b := every univ fun i => sameRow ((x k).2 i) ((y k).2 i)
    (a.1 && b.1,a.2+b.2+8)

theorem sameFamily_iff (x y : Family m) : (sameFamily x y).1 = true ↔ x = y := by
  simp only [sameFamily,every_iff,mem_univ,forall_const,Bool.and_eq_true,sameRow_iff]
  exact ⟨fun h => funext fun k => Prod.ext (funext (h k).1) (funext (h k).2),
    fun h => by rw [h]; simp⟩

def familyOps (m : ℕ) :=
  loop (Full.cap m) (loop (Full.cap m) (loop (width m) 4) + loop (m+1) (loop (width m) 4) + 8)

theorem sameFamily_le (x y : Family m) : (sameFamily x y).2 ≤ familyOps m := by
  apply fin_le
  intro k
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply (fin_le _ fun _ => sameRow_le _ _).trans
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ k.isLt.le)
  · apply (fin_le _ fun _ => sameRow_le _ _).trans
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))

def sameTag (x y : Tag n m) : Meter Bool :=
  let a := every univ fun p => every univ fun i => sameFamily (x.1 p i) (y.1 p i)
  let b := every univ fun k => every univ fun d => (decide (x.2.1 k d = y.2.1 k d),8)
  (a.1 && b.1 && decide (x.2.2 = y.2.2),a.2+b.2+16)

theorem sameTag_iff (x y : Tag n m) : (sameTag x y).1 = true ↔ x = y := by
  simp only [sameTag,every_iff,mem_univ,forall_const,Bool.and_eq_true,decide_eq_true_eq,
    sameFamily_iff]
  exact ⟨fun h => Prod.ext (funext fun p => funext (h.1.1 p))
    (Prod.ext (funext fun k => funext (h.1.2 k)) h.2),fun h => by rw [h]; simp⟩

def tagOps (m : ℕ) :=
  loop 96 (loop 3 (familyOps m)) + loop (Full.cap m) (loop (2*Full.cap m) 8) + 16

theorem sameTag_le (x y : Tag n m) : (sameTag x y).2 ≤ tagOps m := by
    apply Nat.add_le_add_right
    apply Nat.add_le_add
    · apply fin_le
      intro p
      apply fin_le
      intro i
      exact sameFamily_le (x.1 p i) (y.1 p i)
    · apply fin_le
      intro k
      apply fin_le
      intro d
      exact le_rfl

set_option synthInstance.maxSize 4096

variable {H B : ℕ} {S : Type} [DecidableEq S]

def sameOption : Option (Tag n m) → Option (Tag n m) → Meter Bool
  | none,none => (true,0)
  | some x,some y => sameTag x y
  | _,_ => (false,0)

theorem sameOption_iff (x y : Option (Tag n m)) : (sameOption x y).1 = true ↔ x = y := by
  cases x <;> cases y <;> simp only [sameOption,sameTag_iff] <;> simp

theorem sameOption_le (x y : Option (Tag n m)) : (sameOption x y).2 ≤ tagOps m := by
  cases x <;> cases y <;> first | exact Nat.zero_le _ | exact sameTag_le _ _

def sameState (x y : Decorated.State n H B S (Tag n m)) : Meter Bool :=
  let v := sameOption x.2 y.2
  (decide (x.1.code = y.1.code) && v.1,v.2+128)

theorem sameState_iff (x y : Decorated.State n H B S (Tag n m)) :
    (sameState x y).1 = true ↔ x = y := by
  simp only [sameState,Bool.and_eq_true,decide_eq_true_eq,sameOption_iff,
    Ordinary.State.code_inj.eq_iff]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => by rw [h]; simp⟩

theorem sameState_le (x y : Decorated.State n H B S (Tag n m)) :
    (sameState x y).2 ≤ tagOps m + 128 :=
  Nat.add_le_add_right (sameOption_le x.2 y.2) _

def stateEq : DecidableEq (Decorated.State n H B S (Tag n m)) :=
  fun x y => decidable_of_iff _ (sameState_iff x y)

end IntervalSums.Enumerate.Local
