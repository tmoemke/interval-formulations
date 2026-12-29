/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchMass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Two verification copies per position

Each distance has distinct upward and verification coordinates. Two
copies within either kind of coordinate can be indexed by orientation.
The placement below also supports removing any unneeded occurrences.
It can use two extra layers, or two of the sixteen existing layers,
as the grid indices always use a different catalogue summand.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Route
open Classical Flow GridFit Finset
noncomputable section

variable {m e : ℕ} {V : Type}

/-- If an explicit orientation is available, no cardinality choice is
needed for the two copies. -/
def directed (whereAt : V → Route m) (side : V → Bool)
    (hu : ∀ i j, whereAt i = whereAt j → side i = side j → i = j) :
    V ↪ Bool × Route m :=
  ⟨fun i => (side i,whereAt i),fun i j he =>
    hu i j (congrArg Prod.snd he) (congrArg Prod.fst he)⟩

def positions (ix : V ↪ Bool × Route m) (f : Bool ↪ Fin e) :
    V ↪ Fin e × Route m :=
  ⟨fun i => (f (ix i).1,(ix i).2),fun i j he => by
    have hr := congrArg Prod.snd he
    exact ix.injective (Prod.ext (f.injective (congrArg Prod.fst he)) hr)⟩

def firstTwo (he : 2 ≤ e) : Bool ↪ Fin e :=
  ⟨fun b => ⟨b.toNat,by cases b <;> simp <;> omega⟩,by
    intro b a hv
    have ht := congrArg Fin.val hv
    cases b <;> cases a <;> simp_all⟩

def extra : Bool ↪ Fin 18 :=
  ⟨fun b => ⟨16+b.toNat,by cases b <;> decide⟩,by
    intro b a hv
    have ht := congrArg Fin.val hv
    cases b <;> cases a <;> simp_all⟩

def leading : Fin 16 ↪ Fin 18 :=
  ⟨Fin.castLE (by decide), Fin.castLE_injective (by decide)⟩

theorem extra_ne (b : Bool) (i : Fin 16) : extra b ≠ leading i := by
  intro he
  have ht : 16+b.toNat = i.val := congrArg Fin.val he
  omega

theorem multiplicity (ix : V ↪ Bool × Route m) [Fintype V] (d : Route m) :
    Fintype.card {i // (ix i).2 = d} ≤ 2 := by
  rw [← Fintype.card_bool]
  apply Fintype.card_le_of_injective (fun i => (ix i.val).1)
  exact fun i j he => Subtype.ext (ix.injective (Prod.ext he (i.property.trans j.property.symm)))

/-- The two-copy condition can also be supplied as a fiber bound. -/
def byCount [Fintype V] (whereAt : V → Route m)
    (hb : ∀ d, Fintype.card {i // whereAt i = d} ≤ 2) : V ↪ Bool × Route m := by
  let color (d : Route m) : {i // whereAt i = d} ↪ Bool :=
    ((Fintype.equivFin _).toEmbedding.trans
      ⟨Fin.castLE (hb d), Fin.castLE_injective (hb d)⟩).trans
      (Fintype.equivFinOfCardEq Fintype.card_bool).symm.toEmbedding
  apply directed whereAt (fun i => color (whereAt i) ⟨i,rfl⟩)
  intro i j he hc
  have aux (a b : Route m) (ha : whereAt i = a) (hb : whereAt j = b) (h : a = b)
      (hc : color a ⟨i,ha⟩ = color b ⟨j,hb⟩) : i = j := by
    cases h
    exact congrArg Subtype.val ((color a).injective hc)
  exact aux _ _ rfl rfl he hc

end
end IntervalSums.Upper.NamedKey.PatternRoles.Route
