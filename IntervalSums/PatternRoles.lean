/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridFitAllocation

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Indexing the active target computations

At one node the target height is the node height plus the depth below
the target. A computation has one shared random list for both arguments.
Its two grids of marks can occupy different source coordinates, including
when both arguments actually use the same singleton.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Finset
noncomputable section

/-- False denotes the left argument and true the right. A source may be
absent, the target block itself (some false) or its neighbor (some true). -/
abbrev Pattern := {p : Bool → Option Bool // p ≠ fun _ => none}

theorem patterns : Fintype.card Pattern = 8 := by
  unfold Pattern
  rw [Fintype.card_subtype_compl (fun p : Bool → Option Bool => p = fun _ => none),
    Fintype.card_subtype_eq,Fintype.card_fun,Fintype.card_option,Fintype.card_bool]
  decide

/-- Every pair with at least one active argument has a unique pattern. -/
theorem classify (p : Bool → Option Bool) (a : Bool) (ha : p a ≠ none) :
    ∃! q : Pattern, ∀ b, q.val b = p b := by
  have hp : p ≠ fun _ => none := fun h => ha (congrFun h a)
  exact ⟨⟨p,hp⟩,fun _ => rfl,fun _ h => Subtype.ext (funext h)⟩

abbrev Role (m : ℕ) := Fin (m+1) × Pattern × Fin (m+1)
abbrev Distance (m : ℕ) := ℕ → Bool → Fin (Full.cap m)

variable {m : ℕ}

theorem roles (m : ℕ) : Fintype.card (Role m) = (m+1) * (8 * (m+1)) := by
  unfold Role
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,patterns]

def singleton (m : ℕ) : Fin (Full.cap m) := ⟨0,by unfold Full.cap; omega⟩

def height (h : ℕ) (u : Role m) := h + u.1.val

/-- An absent argument does not restrict the common resolution. -/
def distance (k : Distance m) (h : ℕ) (u : Role m) (a : Bool) :=
  if u.2.1.val a = some true then k (height h u) a else singleton m

def exponent (k : Distance m) (h : ℕ) (u : Role m) (a : Bool) :=
  m - (distance k h u a).val / 2

def common (k : Distance m) (h : ℕ) (u : Role m) :=
  min (exponent k h u false) (exponent k h u true)

def Active (k : Distance m) (h : ℕ) (u : Role m) : Prop :=
  u.1.val ≤ common k h u ∧ u.2.2.val < common k h u

theorem upper (k : Distance m) (h : ℕ) (u : Role m) (a : Bool) :
    common k h u ≤ exponent k h u a := by
  cases a
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem common_le (k : Distance m) (h : ℕ) (u : Role m) :
    common k h u ≤ m :=
  (upper k h u false).trans (Nat.sub_le _ _)

theorem local_or_absent (k : Distance m) (h : ℕ) (u : Role m) (a : Bool)
    (ha : u.2.1.val a ≠ some true) :
    distance k h u a = singleton m ∧ exponent k h u a = m := by
  simp [exponent,distance,ha,singleton]

theorem same_singleton (k : Distance m) (h : ℕ) (u : Role m)
    (hs : ∀ a, u.2.1.val a = some false) :
    distance k h u false = distance k h u true ∧ common k h u = m := by
  simp [common,exponent,distance,hs,singleton]

/-- A copy is identified by the argument, its type of source and the
other argument's type. The other argument may be inactive. -/
def copies : Bool × Bool × Option Bool ≃ Fin 12 :=
  Fintype.equivFinOfCardEq (by simp)

abbrev Request (m : ℕ) :=
  {z : Role m × Bool // z.1.2.1.val z.2 ≠ none}

def color (z : Request m) : Fin 12 :=
  copies (z.val.2,(z.val.1.2.1.val z.val.2).getD false,z.val.1.2.1.val (!z.val.2))

theorem color_ne {z w : Request m} (h : z.val.2 ≠ w.val.2) : color z ≠ color w :=
  fun eq => h (congrArg Prod.fst (copies.injective eq))

private theorem active_eq (a b : Option Bool)
    (ha : a ≠ none) (hb : b ≠ none) (h : a.getD false = b.getD false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem color_inj {z w : Request m} (h : color z = color w) :
    z.val.1.2.1 = w.val.1.2.1 ∧ z.val.2 = w.val.2 := by
  obtain ⟨⟨u,a⟩,ha⟩ := z
  obtain ⟨⟨v,b⟩,hb⟩ := w
  have e := copies.injective h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,h₁,h₂⟩ := e
  refine ⟨Subtype.ext (funext fun j => ?_),rfl⟩
  have eq := active_eq _ _ ha hb h₁
  cases a <;> cases j <;> first | exact eq | exact h₂

def grid (u : Role m) (k : Fin (Full.cap m)) : Source m :=
  ⟨k,.inr (.inr (u.1,u.2.2))⟩

def store (k : Distance m) (h : ℕ) (z : Request m) : Fin 12 × Source m :=
  (color z,grid z.val.1 (distance k h z.val.1 z.val.2))

def indices (s : Source m) : Fin (m+1) × Fin (m+1) :=
  match s.2 with
  | .inr (.inr tl) => tl
  | _ => (0,0)

theorem store_injective (k : Distance m) (h : ℕ) : Function.Injective (store k h) := by
  intro z w e
  have hc := color_inj (show color z = color w from congrArg Prod.fst e)
  have he : (z.val.1.1,z.val.1.2.2) = (w.val.1.1,w.val.1.2.2) :=
    congrArg indices (congrArg Prod.snd e)
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  exact Subtype.ext (Prod.ext (Prod.ext hl (Prod.ext hc.1 hr)) hc.2)

def placement (k : Distance m) (h : ℕ) : Request m ↪ Fin 12 × Source m :=
  ⟨store k h,store_injective k h⟩

/-- All active computations reaching the same physical grid need at
most twelve simultaneous source coordinates, independently of m. -/
theorem multiplicity (k : Distance m) (h : ℕ) (s : Source m) :
    Fintype.card {z : Request m // (store k h z).2 = s} ≤ 12 := by
  refine le_trans ?_ (Fintype.card_fin 12).le
  apply Fintype.card_le_of_injective (fun z => color z.val)
  intro z w e
  exact Subtype.ext (store_injective k h (Prod.ext e (z.property.trans w.property.symm)))

theorem room (k : Distance m) (h : ℕ) (u : Role m) (a : Bool) (hu : Active k h u) :
    let i := distance k h u a
    let d := common k h u
    let t := u.1.val
    let l := u.2.2.val
    let B := RawRole.allocation (GridFit.family m) (grid u i).2
    GridFit.Grid (m-i.val/2) (2^d) l ∧
      0 < min (2^d / 2^l) (capacity (2^d) t l) ∧
      min (2^d / 2^l) (capacity (2^d) t l) ≤ B.selected := by
  have g : GridFit.Grid (m-(distance k h u a).val/2) (2^common k h u) u.2.2.val :=
    GridFit.Grid.dyadic hu.2.le (upper k h u a)
  exact ⟨g,GridFit.budget_pos hu.1 hu.2.le,g.room u.1⟩

end
end IntervalSums.Upper.NamedKey.PatternRoles
