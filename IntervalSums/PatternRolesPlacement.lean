/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import IntervalSums.PatternRolesPair

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous placement including unused arguments

A paired list always has a left and a right label. Four extra colors
allow an unused label in each one-sided pattern. It can read a padded
distance-zero occurrence and has no effect on the score.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Comparison.Pivot.Band
noncomputable section

variable {m e : ℕ}

private def patternIndex (a b : Option Bool) : Fin 8 :=
  match a, b with
  | none, none => 0
  | none, some false => 0
  | none, some true => 1
  | some false, none => 2
  | some false, some false => 3
  | some false, some true => 4
  | some true, none => 5
  | some true, some false => 6
  | some true, some true => 7

private def patternAt (i : Fin 8) : Option Bool × Option Bool :=
  match i.val with
  | 0 => (none,some false)
  | 1 => (none,some true)
  | 2 => (some false,none)
  | 3 => (some false,some false)
  | 4 => (some false,some true)
  | 5 => (some true,none)
  | 6 => (some true,some false)
  | _ => (some true,some true)

private def patternEquiv : Pattern ≃ Fin 8 where
  toFun p := patternIndex (p.val false) (p.val true)
  invFun i := ⟨fun b => if b then (patternAt i).2 else (patternAt i).1,by
    intro he
    have hl := congrFun he false
    have hr := congrFun he true
    exact (show ∀ j, (patternAt j).1 ≠ none ∨ (patternAt j).2 ≠ none by decide)
      i |>.elim (fun h => h hl) (fun h => h hr)⟩
  left_inv p := by
    have h : p.val false ≠ none ∨ p.val true ≠ none := by
      by_cases hl : p.val false = none
      · exact Or.inr fun hr => p.property (funext fun b => by cases b <;> simp [hl,hr])
      exact Or.inl hl
    have he : patternAt (patternIndex (p.val false) (p.val true)) = (p.val false,p.val true) := by
      generalize p.val false = a, p.val true = b at *
      rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> first | rfl | simp at h
    apply Subtype.ext
    funext b
    dsimp only
    rw [he]
    cases b <;> rfl
  right_inv := by
    exact (show ∀ i, patternIndex (patternAt i).1 (patternAt i).2 = i by decide)

def paddedColors : Pattern × Bool ≃ Fin 16 :=
  (Equiv.prodCongr patternEquiv finTwoEquiv.symm).trans finProdFinEquiv

def coordinate (c : Fin 16 ↪ Fin e) (k : Distance m) (h : ℕ)
    (u : Role m) (a : Bool) : Fin e × Source m :=
  (c (paddedColors (u.2.1,a)),grid u (distance k h u a))

theorem coordinate_inj {c : Fin 16 ↪ Fin e} {k : Distance m} {h : ℕ}
    {u v : Role m} {a b : Bool} (he : coordinate c k h u a = coordinate c k h v b) :
    u = v ∧ a = b := by
  have hc := paddedColors.injective (c.injective (congrArg Prod.fst he))
  have hg : (u.1,u.2.2) = (v.1,v.2.2) := congrArg indices (congrArg Prod.snd he)
  obtain ⟨hp,ha⟩ := Prod.mk.inj hc
  obtain ⟨ht,hl⟩ := Prod.mk.inj hg
  exact ⟨Prod.ext ht (Prod.ext hp hl),ha⟩

def paired {R : Type} (roles : R ↪ Role m) (c : Fin 16 ↪ Fin e)
    (k : Distance m) (h : ℕ) : R × Bool ↪ Fin e × Source m :=
  ⟨fun z => coordinate c k h (roles z.1) z.2,fun _ _ he =>
    Prod.ext (roles.injective (coordinate_inj he).1) (coordinate_inj he).2⟩

variable (c : Fin 16 ↪ Fin e) (k : Distance m) (h : ℕ) (u : Role m)

theorem separate : coordinate c k h u false ≠ coordinate c k h u true :=
  fun hc => Bool.false_ne_true (coordinate_inj hc).2

abbrev q := (2 : ℕ)^common k h u

theorem grid_at (hu : Active k h u) (a : Bool) :
    Grid (m-(coordinate c k h u a).2.1.val/2) (q k h u) u.2.2.val :=
  (room k h u a hu).1

theorem budget_at (hu : Active k h u) (a : Bool) :
    min (q k h u / 2^u.2.2.val) (capacity (q k h u) u.1.val u.2.2.val) ≤
      (RawRole.allocation (family m) (coordinate c k h u a).2.2).selected :=
  (room k h u a hu).2.2

end
end IntervalSums.Upper.NamedKey.PatternRoles
