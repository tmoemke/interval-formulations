/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalSlotCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Metered local tests for the annotated grammar

The metered tests decide the same propositions as the original rules.
A packet slot is inspected for each active distance, depth, pattern
and role. A failed guard can save work, but the bounds allow every
inner loop to run to completion.
-/
namespace IntervalSums.Enumerate.Local
open Finset Geometry Packets Protocol

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}
    (D : PriceData P L w)

def loop (n b : ℕ) := n * (b + 2) + 1

theorem range_le (n : ℕ) (f : ℕ → Meter Bool) {b : ℕ}
    (h : ∀ i < n, (f i).2 ≤ b) : (every (range n) f).2 ≤ loop n b := by
  simpa only [card_range,loop] using every_le (range n) f (fun i hi => h i (mem_range.mp hi))

theorem fin_le {n : ℕ} (f : Fin n → Meter Bool) {b : ℕ} (h : ∀ i, (f i).2 ≤ b) :
    (every univ f).2 ≤ loop n b := by
  simpa only [card_univ,Fintype.card_fin,loop] using every_le univ f (fun i _ => h i)

def openOps (m z : ℕ) := loop (Full.cap m) (3 * coordOps z + 256)

def opening (b : Tag n m) (e l u : ℕ) : Meter Bool :=
  every (range (Full.cap m)) fun k =>
    (decide (k ≤ e → D.coords.name b e l k 0 =
      originName (D.coords.eval (e-k)) l u),3 * coordOps (Fintype.card Z) + 256)

theorem opening_iff (b : Tag n m) (e l u : ℕ) :
    (opening D b e l u).1 = true ↔ opens P L w b e l u := by
  simp only [opening,every_iff,mem_range,decide_eq_true_eq,D.coords.opens_iff]

theorem opening_le (b : Tag n m) (e l u : ℕ) :
    (opening D b e l u).2 ≤ openOps m (Fintype.card Z) :=
  range_le _ _ fun _ _ => le_rfl

abbrev Slots := ℕ → ℕ → Fin 96 → Fin 3 → Meter Bool

def allSlots (m e : ℕ) (f : Slots) : Meter Bool :=
  every (range (Full.cap m)) fun k =>
    every (range (k+(m-k/2)+1)) fun d =>
      if k ≤ e+d then every univ fun p => every univ (f k d p)
      else (true,2)

theorem allSlots_iff (m e : ℕ) (f : Slots) :
    (allSlots m e f).1 = true ↔ ∀ k d, live m e k d → ∀ p i, (f k d p i).1 = true := by
  simp only [allSlots,every_iff,mem_range,Nat.lt_succ_iff]
  constructor
  · intro h k d hd
    simpa only [if_pos hd.2.1,every_iff,mem_univ,forall_const] using h k hd.1 d hd.2.2
  · intro h k hk d hd
    split
    · next he =>
        simpa only [every_iff,mem_univ,forall_const] using h k d ⟨hk,he,hd⟩
    · rfl

def slotsOps (m z : ℕ) :=
  loop (Full.cap m) (loop (Full.cap m + m) (loop 96 (loop 3 (slotOps m z))))

theorem allSlots_le (m e z : ℕ) (f : Slots)
    (hf : ∀ k d p i, (f k d p i).2 ≤ slotOps m z) :
    (allSlots m e f).2 ≤ slotsOps m z := by
  apply range_le
  intro k hk
  let c := loop 96 (loop 3 (slotOps m z))
  apply le_trans (b := loop (k+(m-k/2)+1) c)
  · apply range_le
    intro d hd
    split
    · exact fin_le _ fun p => fin_le _ (hf k d p)
    · change 2 ≤ 96 * (loop 3 (slotOps m z) + 2) + 1
      omega
  · exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))

def checkOps (m z : ℕ) := openOps m z + slotsOps m z + 128

def leaf (b : Tag n m) (l u : ℕ) : Meter Bool :=
  let v := opening D b 0 l u
  let a := allSlots m 0 (leafSlot D b l u)
  (v.1 && a.1,v.2 + a.2 + 128)

theorem leaf_iff (b : Tag n m) (l u : ℕ) :
    (leaf D b l u).1 = true ↔ (Protocol.rules P L w m).leaf l u b := by
  simp only [leaf,Bool.and_eq_true,opening_iff,allSlots_iff,leafSlot_iff]
  rfl

theorem leaf_le (b : Tag n m) (l u : ℕ) :
    (leaf D b l u).2 ≤ checkOps m (Fintype.card Z) :=
  Nat.add_le_add_right (Nat.add_le_add (opening_le ..)
    (allSlots_le _ _ _ _ (leafSlot_le D b l u))) _

def node (h l j u : ℕ) (b : Tag n m) (x y : Option (Tag n m)) : Meter Bool :=
  let e := h-1
  let v := opening D b (e+1) l u
  let a := allSlots m (e+1) (nodeSlot D b e l j u x y)
  (v.1 && (@decide _ (checkUpdate b false x) && (@decide _ (checkUpdate b true y) && a.1)),
    v.2 + a.2 + 128)

theorem node_iff (h l j u : ℕ) (b : Tag n m) (x y : Option (Tag n m)) :
    (node D h l j u b x y).1 = true ↔ (Protocol.rules P L w m).node h l j u b x y := by
  simp only [node,Bool.and_eq_true,opening_iff,allSlots_iff,nodeSlot_iff,decide_eq_true_eq]
  rfl

theorem node_le (h l j u : ℕ) (b : Tag n m) (x y : Option (Tag n m)) :
    (node D h l j u b x y).2 ≤ checkOps m (Fintype.card Z) :=
  Nat.add_le_add_right (Nat.add_le_add (opening_le ..)
    (allSlots_le _ _ _ _ (nodeSlot_le D b (h-1) l j u x y))) _

end IntervalSums.Enumerate.Local
