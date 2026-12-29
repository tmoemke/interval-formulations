/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Enumerate
public import IntervalSums.PacketState

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating ordered rows without enumerating arbitrary functions

Prepending a head requires at most one comparison, with the old
first element. Every shorter row embeds in the final row by padding
on the left with zero. This bounds all visits, including rejections.
-/
namespace IntervalSums.Enumerate
open ListCode

namespace Row

variable {s C : ℕ}

def empty (C : ℕ) : Lists 0 C := ⟨Fin.elim0,fun {i} => Fin.elim0 i⟩

def nil (C : ℕ) : Enumeration (Lists 0 C) where
  entries := [empty C]
  visits := 1
  nodup := by simp
  listed := fun v => List.mem_singleton.mpr (Subtype.ext (funext fun i => Fin.elim0 i))

def allowed (x : Fin C) (v : Lists s C) : Bool :=
  if h : 0 < s then decide (x ≤ v.val ⟨0,h⟩) else true

private theorem allowed_iff (x : Fin C) (v : Lists s C) :
    allowed x v = true ↔ ∀ i, x ≤ v.val i := by
  constructor
  · intro h i
    have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
    rw [allowed,dif_pos hs,decide_eq_true_eq] at h
    exact h.trans (v.property (show (⟨0,hs⟩ : Fin s) ≤ i from Nat.zero_le _))
  intro h
  unfold allowed
  split
  · exact decide_eq_true (h _)
  rfl

def cons (x : Fin C) (v : Lists s C) (h : allowed x v = true) : Lists (s+1) C :=
  ⟨Fin.cons x v.val,by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => le_rfl
    · rename_i j
      simp only [Fin.cons_zero,Fin.cons_succ]
      exact fun _ => (allowed_iff x v).mp h j
    · simp
    · simp only [Fin.cons_succ,Fin.succ_le_succ_iff]
      exact fun h => v.property h⟩

private theorem cons_inj {x y : Fin C} {v u : Lists s C}
    {h : allowed x v = true} {g : allowed y u = true}
    (he : cons x v h = cons y u g) : x = y ∧ v = u := by
  obtain ⟨h₁,h₂⟩ := (@Fin.cons_inj s (fun _ => Fin C) x y v.val u.val).mp (congrArg Subtype.val he)
  exact ⟨h₁,Subtype.ext h₂⟩

def extend (p : Fin C × Lists s C) : Option (Lists (s+1) C) :=
  if h : allowed p.1 p.2 then some (cons p.1 p.2 h) else none

theorem unique (p q : Fin C × Lists s C) (u : Lists (s+1) C)
    (hp : extend p = some u) (hq : extend q = some u) : p = q := by
  unfold extend at hp hq
  split at hp <;> try contradiction
  split at hq <;> try contradiction
  exact Prod.ext_iff.mpr (cons_inj (Option.some.inj (hp.trans hq.symm)))

theorem complete (v : Lists (s+1) C) :
    ∃ p : Fin C × Lists s C, extend p = some v := by
  let w : Lists s C := ⟨Fin.tail v.val,fun _ _ h => v.property (Fin.succ_le_succ_iff.mpr h)⟩
  have ha : allowed (v.val 0) w = true :=
    (allowed_iff ..).mpr (fun i => v.property (Fin.zero_le i.succ))
  refine ⟨(v.val 0,w),?_⟩
  rw [extend,dif_pos ha]
  exact congrArg some (Subtype.ext (Fin.cons_self_tail v.val))

theorem length_mono (hC : 0 < C) (s : ℕ) :
    Fintype.card (Lists s C) ≤ Fintype.card (Lists (s+1) C) := by
  let z : Fin C := ⟨0,hC⟩
  have h (v : Lists s C) : allowed z v = true :=
    (allowed_iff ..).mpr (fun _ => Nat.zero_le _)
  let inject (v : Lists s C) := cons z v (h v)
  exact Fintype.card_le_of_injective inject (fun _ _ he => (cons_inj he).2)

end Row

def rows (C : ℕ) : (s : ℕ) → Enumeration (Lists s C)
  | 0 => Row.nil C
  | s+1 => ((Enumeration.fins C).prod (rows C s)).filterMap Row.extend Row.unique Row.complete

open Classical
variable {C s : ℕ}

theorem rows_visits (C s : ℕ) :
    (rows C (s+1)).visits =
      C + (rows C s).visits + 2*C*Fintype.card (Lists s C) := by
  rw [rows,Enumeration.filterMap,Enumeration.prod_visits,Enumeration.length,
    Fintype.card_prod,Fintype.card_fin]
  unfold Enumeration.fins
  dsimp only
  ring

theorem rows_bound (hC : 0 < C) (s : ℕ) :
    (rows C s).visits ≤ (1 + 3*C*s) * Fintype.card (Lists s C) := by
  induction s with
  | zero =>
    rw [← (rows C 0).length]
    simp only [rows,Row.nil,List.length_singleton]
    omega
  | succ s ih =>
    rw [rows_visits]
    have hp : 0 < Fintype.card (Lists s C) :=
      Fintype.card_pos_iff.mpr ⟨⟨fun _ => ⟨0,hC⟩,monotone_const⟩⟩
    have hc := Nat.le_mul_of_pos_right C hp
    apply le_trans _ (Nat.mul_le_mul_left _ (Row.length_mono hC s))
    rw [show (1 + 3*C*(s+1)) * Fintype.card (Lists s C) =
      (1 + 3*C*s) * Fintype.card (Lists s C) + 3 * (C * Fintype.card (Lists s C)) by ring,
      mul_assoc 2]
    omega

theorem packet_row_bound (m k i : ℕ) :
    (rows (cells m k) (Packets.len m k i)).visits ≤
      (1 + 3*cells m k*Packets.len m k i) * 2^(capacity m k i * (5+6*k+2*i)) := by
  apply (rows_bound (by unfold cells; positivity) _).trans
  exact Nat.mul_le_mul_left _ (card_bound m k i le_rfl)

end IntervalSums.Enumerate
