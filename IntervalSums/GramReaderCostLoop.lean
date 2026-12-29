/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostFrame
public import IntervalSums.GramReadyProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Metered scans of the two kinds of physical records

For the gates we charge each named path, a traversal of the pivot tree
and a scan of all boundary pairs. The factor checks visit every boundary,
retained pivot and request slot. This deliberately pays for checks skipped
by short-circuit evaluation. The same scan combinator checks the two
endpoint scripts of a compressed header.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational
  Comparison.Pivot.Band Comparison.Pivot Comparison.Batch Upper

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536

structure Scan where
  ok : Bool
  visits : ℕ

namespace Scan
variable {J : Type} {a D d f n s b U : ℕ}

def ask (p : Prop) [Decidable p] (cost : ℕ) : Scan := ⟨decide p,cost⟩
def both (x y : Scan) : Scan := ⟨x.ok && y.ok, x.visits + y.visits⟩
def given (p : Prop) [Decidable p] (cost : ℕ) (x : Scan) : Scan :=
  ⟨if p then x.ok else true, cost + x.visits⟩
def every [Fintype J] (g : J → Scan) : Scan :=
  ⟨decide (∀ j, (g j).ok = true), ∑ j, (g j).visits⟩
def rat (x : Scan) : ℚ := if x.ok then 1 else 0

theorem every_le [Fintype J] {g : J → Scan} {v : ℕ} (h : ∀ j, (g j).visits ≤ v) :
    (every g).visits ≤ Fintype.card J * v := by
  refine (sum_le_card_nsmul _ _ v (fun j _ => h j)).trans_eq ?_
  rw [card_univ,smul_eq_mul]

@[simp] theorem every_iff [Fintype J] (g : J → Scan) :
    (every g).ok = true ↔ ∀ j, (g j).ok = true := decide_eq_true_iff

@[simp] theorem given_iff (p : Prop) [Decidable p] (cost : ℕ) (x : Scan) :
    (given p cost x).ok = true ↔ (p → x.ok = true) := by
  by_cases h : p <;> simp [given,h]

@[simp] theorem both_iff (x y : Scan) :
    (both x y).ok = true ↔ x.ok = true ∧ y.ok = true := by simp [both]

@[simp] theorem ask_iff (p : Prop) [Decidable p] (cost : ℕ) :
    (ask p cost).ok = true ↔ p := decide_eq_true_iff

section Boundary
variable {S : Finset ℚ} (v : Guess n S) (j : ℕ) (y : ℚ)

def boundary := every fun t : S =>
  ask (y < t.val ↔ j < threshold v t.val) (S.card+1)

@[simp] theorem boundary_iff : (boundary v j y).ok = true ↔ Rational.consistent v j y := by
  simp [boundary,Rational.consistent]

theorem boundary_visits : (boundary v j y).visits = S.card * (S.card+1) := by
  simp [boundary,every,ask]

end Boundary

private theorem rectangle (p k r f t l : ℕ) :
    r*(r+1) + k*((p+1) + (r+1)^2 + (t+1)*(f+2)) ≤ 4*checks p k r f t l := by
  have h₁ : r*(r+1) ≤ checks p k r f t l := by
    have h : r*(r+1) ≤ (r+1)^2 := by rw [pow_two]; gcongr; omega
    unfold checks
    exact h.trans ((((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₂ : k*(p+1) ≤ checks p k r f t l := by
    rw [Nat.mul_comm]
    unfold checks
    refine le_trans (b := (p+1)^3 * (k+1)) (Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
      (Nat.le_succ _)) ?_
    iterate 4 first | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact le_rfl
  have h₃ : k*(r+1)^2 ≤ checks p k r f t l := by
    unfold checks
    iterate 3 first | apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have h₄ : k*((t+1)*(f+2)) ≤ checks p k r f t l := by
    rw [Nat.mul_comm (t+1),← Nat.mul_assoc]
    unfold checks
    apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity))
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    exact ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Nat.mul_add k,Nat.mul_add k]
  omega

section Row
variable (c : Cell) (u : Row a D d f c.real s b U) {hU : 0 < U}
    (t : Comparison.Seed U hU) (v : Transcript.Lists c u) (j : ℕ) (y : ℚ)

local notation "P₀" => perfect a
local notation "K₀" => (P₀).kept u.1.val
local notation "S₀" => Transcript.sites c u
local notation "L₀" => Budget.Name (P₀).size (walks s b) × Comparison.Slot (Comparison.steps U)

def rowGate :=
  letI := keptFintype (perfect a) u.1.val
  every fun i : K₀ =>
    let x := u.2.1.val i
    ask (check v a D (2^f) c i.val x)
      ((P₀).size+1 + ((S₀).card+1)^2 + (x.path.length+1))

def rowFactor :=
  letI := keptFintype (perfect a) u.1.val
  both (boundary v j y) (every fun i : K₀ =>
    given ((P₀).orderAt 0 i.val = j) ((P₀).size+1) (every fun l : L₀ =>
      let x := u.2.1.val i
      given (l.1.1 = i.val) 1
        ⟨Transcript.reply t (raw (follow c x.path) (x.bits d) d y) (u.2.2.val l),x.path.length⟩))

theorem rowGate_eq : (rowGate c u v).rat = Transcript.gate c u v := by
  simp [rowGate,rat,Transcript.gate]

theorem rowFactor_eq : (rowFactor c u t v j y).rat = Transcript.factor c u t v j y := by
  simp [rowFactor,rat,Transcript.factor]

theorem rowGate_le : (rowGate c u v).visits ≤ 4 * transcript c u := by
  letI := keptFintype (perfect a) u.1.val
  unfold rowGate
  refine le_trans (every_le (v := (P₀).size+1 + ((S₀).card+1)^2 +
    (probes a s b U + 1)*(f+2)) ?_) ?_
  · intro i
    exact Nat.add_le_add_left ((Nat.succ_le_succ (u.2.1.val i).depth).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _
  rw [Fintype.card_coe,transcript,retained_eq]
  exact (Nat.le_add_left _ _).trans (rectangle ..)

theorem rowFactor_le : (rowFactor c u t v j y).visits ≤ 4 * transcript c u := by
  letI := keptFintype (perfect a) u.1.val
  unfold rowFactor
  dsimp only [both]
  rw [boundary_visits]
  refine le_trans (Nat.add_le_add_left (every_le (v := (P₀).size+1 + ((S₀).card+1)^2 +
    (probes a s b U + 1)*(f+2)) ?_) _) ?_
  · intro i
    apply Nat.add_le_add (Nat.le_add_right _ _)
    refine le_trans (every_le (v := f+2) ?_) (Nat.mul_le_mul_right _ (Nat.le_succ _))
    intro l
    have h := (u.2.1.val i).depth
    dsimp only [given]
    omega
  rw [Fintype.card_coe,transcript,retained_eq]
  exact rectangle ..

end Row

section Panel
variable (c : Cell) (u : Marking a D d f) (v : Panel.Lists u c) (j : ℕ) (y : ℚ)
local notation "P₀" => perfect a
local notation "S₀" => Panel.sites u c

def panelGate := every fun i : u.1.val =>
  let x := (u.2 i).1
  ask (check v a D (2^f) c i.val x)
    ((P₀).size+1 + ((S₀).card+1)^2 + (x.path.length+1))

def panelFactor := both (boundary v j y) (every fun i : u.1.val =>
  let x := (u.2 i).1
  given ((P₀).orderAt 0 i.val = j) ((P₀).size+1)
    (ask ((u.2 i).2 = raw (follow c x.path) (x.bits d) d y) (x.path.length+1)))

theorem panelGate_eq : (panelGate c u v).rat = Panel.gate u c v := by
  simp [panelGate,rat,Panel.gate]

theorem panelFactor_eq : (panelFactor c u v j y).rat = Panel.factor u c v j y := by
  simp [panelFactor,rat,Panel.factor]

theorem panelGate_le : (panelGate c u v).visits ≤ 4 * panel c u := by
  refine le_trans (every_le (v := (P₀).size+1 + ((S₀).card+1)^2 + (0+1)*(f+2)) ?_) ?_
  · intro i
    exact Nat.add_le_add_left ((Nat.succ_le_succ (u.2 i).1.depth).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _
  rw [Fintype.card_coe]
  exact (Nat.le_add_left _ _).trans (rectangle ..)

theorem panelFactor_le : (panelFactor c u v j y).visits ≤ 4 * panel c u := by
  unfold panelFactor
  dsimp only [both]
  rw [boundary_visits]
  refine le_trans (Nat.add_le_add_left (every_le (v := (P₀).size+1 + ((S₀).card+1)^2 +
    (0+1)*(f+2)) ?_) _) ?_
  · intro i
    exact Nat.add_le_add (Nat.le_add_right _ _)
      ((Nat.succ_le_succ (u.2 i).1.depth).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  rw [Fintype.card_coe]
  exact rectangle ..

end Panel

section Script
open Uniform
variable {m : ℕ} (t : ShortHeader.SeedAt n m)
    (x : Script (Uniform.scale n m) (Uniform.scale n m)) (y : Comparison.Number d)

def replies := every fun i => every fun j =>
  (⟨Script.agrees (Comparison.truthful t y) ((x i).val j),1⟩ : Scan)

theorem replies_eq : (replies t x y).ok = Script.check t x y := by
  simp [replies,every,Script.check]

theorem replies_visits : (replies t x y).visits = script n m := by
  simp [replies,every,script]

variable {M : ℕ} (e : ShortHeader.Replies n m) (v : ℚ) (w : Option (ShortHeader.Code n m M))

def accepted := every fun b =>
  replies t (e b) (ShortHeader.point n ((w.map fun z => ShortHeader.endpoint v z b).getD 0))

theorem accepted_eq : (accepted t e v w).ok = ShortHeader.accepted t e v w := by
  simp only [accepted,every,replies_eq,ShortHeader.accepted]

theorem accepted_visits : (accepted t e v w).visits = 2 * script n m := by
  simp [accepted,every,replies_visits]

end Script

section Readers
open Flow.TreeGram.Automaton
variable {H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℚ) (r : Fin (n+1)) (h l o : ℕ)
    (c : Cell) (u : Row a D d f c.real s b U) {hU : 0 < U}
    (t : Comparison.Seed U hU) (w : Marking a D d f)

local notation "Label" => Decor P X δ H E (TurnRead.rules k)

/-- The measured gates and factors can replace the original callbacks
inside the very readers used by `Raw.compiled` and `SlotPlan.read`. -/
theorem row_reader :
    batch a r h l o (Transcript.sites c u).card (fun v => (rowGate c u v).rat)
      (fun v j i => (rowFactor c u t v j (T i)).rat) =
        (Transcript.reader c u t T r h l o : Test Label) := by
  simp only [Transcript.reader,rowGate_eq,rowFactor_eq]

theorem panel_reader :
    batch a r h l o (Panel.sites w c).card (fun v => (panelGate c w v).rat)
      (fun v j i => (panelFactor c w v j (T i)).rat) =
        (Panel.reader w c T r h l o : Test Label) := by
  simp only [Panel.reader,panelGate_eq,panelFactor_eq]

theorem slot_reader (p : BlockPlan n) :
    p.combine a (Transcript.sites c u).card (fun v => (rowGate c u v).rat)
      (fun v j i => (rowFactor c u t v j (T i)).rat) =
        (p.reader t T c u : Test Label) := by
  simp only [BlockPlan.reader,rowGate_eq,rowFactor_eq]

end Readers
end Scan
end IntervalSums.Signed.Gram.ReaderCost
