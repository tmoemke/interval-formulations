/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleSweep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Midpoint estimates at an adaptive cut

Take the midpoint in each direction and normalize before applying a
score. The half-width guarantee holds at once for every score that is
1-Lipschitz in the maximum norm on the unit square.
-/
namespace IntervalSums.AdaptiveScale.Midpoint
open Adaptive Machine

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

def mid (D : α) (a b : ℕ) := min 1 (((a+b : ℕ):α)/(2*D))

def pair (D : α) (v : View) (J : Cell) (j : ℕ) : α × α :=
  (mid D (v.read J true false j) (v.read J true true j),
   mid D (v.read J false false j) (v.read J false true j))

def actual (D : α) (f : Load) (j : ℕ) : α × α :=
  (min 1 (f true j / D),min 1 (f false j / D))

def unit (z : α × α) := (0 ≤ z.1 ∧ z.1 ≤ 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1)

def Lipschitz (F : α × α → α) := ∀ p q, unit p → unit q →
  |F p - F q| ≤ max |p.1 - q.1| |p.2 - q.2|

private theorem truncate (a b e : α) (h : |a-b| ≤ e) :
    |min 1 a - min 1 b| ≤ e := by
  have ha := abs_le.mp h
  rw [abs_le,min_def,min_def]
  split_ifs <;> constructor <;> linarith

variable {D : α}
private theorem direction (hd : 0 < D) {a b k W : ℕ}
    (bounds : a ≤ k ∧ k ≤ b) (w : b ≤ a + W) :
    |mid D a b - min 1 (k / D)| ≤ W / (2*D) := by
  apply truncate
  have e : (k : α)/D = (2*k)/(2*D) := by
    exact (mul_div_mul_left _ _ (two_ne_zero : (2:α) ≠ 0)).symm
  have u : (0:α) < 2*D := by positivity
  rw [e,← sub_div,abs_div,abs_of_pos u,div_le_div_iff_of_pos_right u,abs_le]
  have c₁ : (a:α) ≤ k := by exact_mod_cast bounds.1
  have c₂ : (k:α) ≤ b := by exact_mod_cast bounds.2
  have c₃ : (b:α) ≤ a + (W:α) := by exact_mod_cast w
  push_cast
  constructor <;> linarith

theorem error {v : View} {J K : Cell} {C h j : ℕ} {f : Load}
    (g : v.Valid C h) (e : J.Fits h) (tr : v.Tracks J K f) (hj : K.Has j)
    (hd : 0 < D) {F : α × α → α} (hf : Lipschitz F) :
    |F (pair D v J j) - F (actual D f j)| ≤ ((C*h : ℕ):α)/(2*D) := by
  have p := tr true j hj
  have q := tr false j hj
  have w := View.width g e j
  have h₁ : unit (pair D v J j) := by
    unfold unit pair mid
    exact ⟨⟨le_min zero_le_one (by positivity),min_le_left _ _⟩,
      ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩⟩
  have h₂ : unit (actual D f j) := by
    unfold unit actual
    exact ⟨⟨le_min zero_le_one (by positivity),min_le_left _ _⟩,
      ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩⟩
  exact (hf _ _ h₁ h₂).trans (max_le (direction hd p (by omega)) (direction hd q (by omega)))

structure Input where
  D : ℚ
  view : View
  root : Cell
  j : ℕ

namespace Input

def tape (v : Input) := Frame.encode (Frame.encode (ratField v.D) (field v.j))
  (Frame.encode v.view.code v.root.code)

def output (v : Input) :=
  let p := pair v.D v.view v.root v.j
  Frame.encode (ratField p.1) (ratField p.2)

theorem pt : PT (fun v => v.tape.length) tape output := by
  have z : PT (fun v => v.tape.length) tape tape := PT.id (Bound.base _)
  unfold tape at z
  have r (d u : Bool) := View.read_pt d u z.right.left z.right.right z.left.right
  have hd := (PT.const z.input (ratField 2)).mulRat z.left.left
  have hm (d : Bool) := (PT.const z.input (ratField 1)).minRat
    (((r d false).addNat (r d true)).natRat.divRat hd)
  exact (hm true).pair (hm false)

theorem tapes : Tapes (fun v => v.tape.length) tape output := pt.tapes

end Input
end IntervalSums.AdaptiveScale.Midpoint
