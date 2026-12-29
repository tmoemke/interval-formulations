/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Threshold
public import IntervalSums.LowerRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Products of shared-prefix experiments

The extra coordinate X carries row letters already exposed. The column
function can depend on them, which is essential after the first split.
Its second moment is measured on uniform columns and the exposed rows.
-/
namespace IntervalSums.Lower.Prefix
open Finset Flow
noncomputable section

variable {m A : ℕ} {θ : ℝ} (S : Scheme A θ)
abbrev Col (m A : ℕ) := Fin m → Fin A
abbrev Pair (m A : ℕ) := Test m A × Col m A

def cons {B : Type} (b : B) (v : Fin m → B) : Fin (m+1) → B :=
  Fin.cons (α := fun _ => B) b v

@[simp] theorem cons_zero {B : Type} (b : B) (v : Fin m → B) : cons b v 0 = b := rfl
@[simp] theorem cons_succ {B : Type} (b : B) (v : Fin m → B) (i : Fin m) :
    cons b v i.succ = v i := by simp [cons]

def one (b : Bool) : Law (Threshold A × Fin A) :=
  Law.mix S.row.weight S.row.nonneg fun i =>
    let t := S.row.draw i
    (t.side b).map (fun w => (t.cut,w))

theorem one_avg (b : Bool) (f : Threshold A × Fin A → ℝ) :
    (one S b).avg f = S.row.avg fun t => (t.side b).avg fun w => f (t.cut,w) := by
  rw [one, Law.mix_avg]
  rfl

theorem one_good (b : Bool) : (one S b).Supports
    (fun p => bit p.1 p.2 = if b then 1 else 0) := by
  apply Law.mix_support
  intro i _ j hj
  exact (S.row.draw i).realizes b j hj

def joint : {m : ℕ} → Bits m → Law (Pair m A)
  | 0, _ => Law.pure (Fin.elim0,Fin.elim0)
  | _+1, z => (one S (z 0)).pair (joint (Fin.tail z)) fun a p => (cons a.1 p.1,cons a.2 p.2)

theorem joint_normal (z : Bits m) : (joint S z).Normal := by
  induction m with
  | zero => simp [Law.Normal,joint]
  | succ m ih =>
    rw [Law.Normal, joint, Law.pair_avg, one_avg]
    simp_rw [show (joint S (Fin.tail z)).avg (fun _ => 1) = 1 from ih _]
    simp_rw [show ∀ t : Probe A, (t.side (z 0)).avg (fun _ => 1) = 1 from fun t => t.normal _]
    exact S.rows

def Matches (z : Bits m) (p : Pair m A) :=
  ∀ i, bit (p.1 i) (p.2 i) = if z i then 1 else 0

theorem joint_good (z : Bits m) : (joint S z).Supports (Matches z) := by
  induction m with
  | zero => exact fun _ _ i => i.elim0
  | succ m ih =>
    rw [joint]
    refine Law.pair_support _ _ (one_good S (z 0)) (ih (Fin.tail z)) _ ?_
    intro a p ha hp
    rw [Matches,Fin.forall_fin_succ]
    exact ⟨ha,fun i => by simpa [Fin.tail] using hp i⟩

def columns : (m : ℕ) → Law (Col m A)
  | 0 => Law.pure Fin.elim0
  | m+1 => S.col.pair (columns m) cons

theorem columns_normal (m : ℕ) : (columns S m).Normal := by
  induction m with
  | zero => simp [columns,Law.Normal]
  | succ m ih =>
    rw [Law.Normal,columns,Law.pair_avg, (columns S m).avg_const ih]
    exact S.cols

variable {X : Type 1} (L : Law X)

def rect (h : X → Test m A → ℝ) (g : X → Col m A → ℝ) (z : Bits m) :=
  L.avg fun x => (joint S z).avg fun p => h x p.1 * g x p.2

def energy (g : X → Col m A → ℝ) :=
  L.avg fun x => (columns S m).avg (sq (g x))

def next (h : X → Test (m+1) A → ℝ) (xt : X × Probe A) (r : Test m A) :=
  h xt.1 (cons xt.2.cut r)

def step (g : X → Col (m+1) A → ℝ) (s : Option Bool)
    (xt : X × Probe A) (w : Col m A) :=
  part s (fun a => g xt.1 (cons a w)) xt.2

def expose := L.pair S.row Prod.mk

theorem expose_normal (hL : L.Normal) : (expose S L).Normal := by
  rw [Law.Normal, expose, Law.pair_avg, S.row.avg_const S.rows]
  exact hL

theorem step_energy (g : X → Col (m+1) A → ℝ) (hg : ∀ x w, 0 ≤ g x w) (s : Option Bool) :
    energy S (expose S L) (step g s) ≤ (factor θ s)^2 * energy S L g := by
  rw [energy,expose,Law.pair_avg,energy,← mul_avg]
  apply L.avg_mono
  intro i _
  rw [swap S.row (columns S m),columns,Law.pair_avg,swap S.col (columns S m),← mul_avg]
  apply Law.avg_mono
  intro j _
  exact S.energy s (fun a => g (L.draw i) (cons a ((columns S m).draw j))) (fun _ => hg _ _)

theorem rect_split (h : X → Test (m+1) A → ℝ) (g : X → Col (m+1) A → ℝ)
    (b : Bool) (z : Bits m) :
    rect S L h g (cons b z) = rect S (expose S L) (next h) (step g none) z +
      rect S (expose S L) (next h) (step g (some b)) z := by
  have he : Fin.tail (cons b z) = z := by funext i; simp [Fin.tail]
  simp only [rect,joint,cons_zero,he,Law.pair_avg,expose,one_avg]
  rw [← L.avg_add]
  apply L.avg_congr
  intro i _
  rw [← S.row.avg_add]
  apply S.row.avg_congr
  intro j _
  rw [swap _ (joint S z),← Law.avg_add]
  apply Law.avg_congr
  intro k _
  rw [mul_avg,← mul_add]
  exact congrArg (_ * ·) (split b (fun a => g (L.draw i) (cons a _)) (S.row.draw j))

end
end IntervalSums.Lower.Prefix
