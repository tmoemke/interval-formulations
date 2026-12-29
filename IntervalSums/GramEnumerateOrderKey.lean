/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical ordering keys for executable alphabet lists

A finite set does not in general expose a computable list order.
We sort by injective lists of natural numbers. The prefix for a
pair stores the length of the first list, avoiding the growth of
integer pairing functions on nested products.
-/
namespace IntervalSums.Enumerate

class Flat (α : Type) where
  key : α → List ℕ
  inj : Function.Injective key

namespace Flat

variable {α β : Type}

def join (a b : List ℕ) := a.length :: (a ++ b)

def array : List (List ℕ) → List ℕ
  | [] => []
  | a :: as => join a (array as)

theorem join_inj {a b c d : List ℕ} (h : join a b = join c d) : a = c ∧ b = d :=
  List.append_inj (List.cons.inj h).2 (List.cons.inj h).1

theorem array_inj : Function.Injective array := by
  intro x
  induction x with
  | nil => rintro (_|⟨b,y⟩) h <;> first | rfl | contradiction
  | cons a x ih =>
    rintro (_|⟨b,y⟩) h
    · contradiction
    exact congrArg₂ List.cons (join_inj h).1 (ih (join_inj h).2)

def order (α : Type) [Flat α] : LinearOrder α := LinearOrder.lift' key inj

def equality (α : Type) [Flat α] : DecidableEq α :=
  fun x y => decidable_of_iff (key x = key y) inj.eq_iff

def sort [Flat α] (K : Finset α) : List α :=
  letI := order α
  K.sort (· ≤ ·)

theorem mem_sort [Flat α] (K : Finset α) (x : α) : x ∈ sort K ↔ x ∈ K := by
  letI := order α
  exact Finset.mem_sort (· ≤ ·)

theorem sort_inj [Flat α] : Function.Injective (sort (α := α)) := by
  intro K L h
  ext i
  rw [← mem_sort,← mem_sort,h]

def elements (α : Type) [Flat α] [Fintype α] := sort (Finset.univ : Finset α)

theorem listed [Flat α] [Fintype α] (x : α) : x ∈ elements α :=
  (mem_sort _ x).mpr (Finset.mem_univ _)

theorem nodup (α : Type) [Flat α] [Fintype α] : (elements α).Nodup := by
  letI := order α
  exact Finset.sort_nodup _ (· ≤ ·)

theorem length (α : Type) [Flat α] [Fintype α] :
    (elements α).length = Nat.card α := by
  letI := order α
  rw [elements,sort,Finset.length_sort,Finset.card_univ,Nat.card_eq_fintype_card]

def lift [Flat β] (f : α → β) (h : Function.Injective f) : Flat α :=
  ⟨fun x => key (f x),inj.comp h⟩

instance : Flat ℕ := ⟨fun i => [i],fun _ _ h => (List.cons.inj h).1⟩
instance : Flat Bool := lift Bool.toNat (by intro x y; cases x <;> cases y <;> decide)
instance : Flat Unit := ⟨fun _ => [],fun _ _ _ => Subsingleton.elim _ _⟩
instance (n : ℕ) : Flat (Fin n) := lift Fin.val (fun _ _ => Fin.ext)
instance (n : ℕ) [NeZero n] : Flat (ZMod n) := lift ZMod.val (ZMod.val_injective n)
instance [Flat α] (p : α → Prop) : Flat (Subtype p) := lift Subtype.val Subtype.val_injective

instance [Flat α] : Flat (Option α) where
  key x := match x with | none => [] | some y => 0 :: key y
  inj := by
    rintro (_|x) (_|y) h <;> try first | rfl | contradiction
    exact congrArg some (inj (List.cons.inj h).2)

instance [Flat α] [Flat β] : Flat (α ⊕ β) where
  key x := match x with | .inl y => 0 :: key y | .inr y => 1 :: key y
  inj := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (inj (List.cons.inj h).2)
    · exact (Nat.zero_ne_one (List.cons.inj h).1).elim
    · exact (Nat.zero_ne_one (List.cons.inj h).1.symm).elim
    exact congrArg Sum.inr (inj (List.cons.inj h).2)

instance [Flat α] [Flat β] : Flat (α × β) where
  key x := join (key x.1) (key x.2)
  inj := fun _ _ h => Prod.ext (inj (join_inj h).1) (inj (join_inj h).2)

instance [Flat α] : Flat (List α) :=
  ⟨fun v => array (v.map key),array_inj.comp (List.map_injective_iff.mpr inj)⟩

instance [Flat α] : Flat (Finset α) := lift sort sort_inj

instance {X : α → Type} [Flat α] [∀ i, Flat (X i)] : Flat (Σ i, X i) where
  key x := join (key x.1) (key x.2)
  inj := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have h : i = j := inj (join_inj he).1
    subst j
    exact congrArg (Sigma.mk i) (inj (join_inj he).2)

instance {X : α → Type} [Flat α] [Fintype α] [∀ i, Flat (X i)] : Flat (∀ i, X i) where
  key x := array ((elements α).map fun i => key (x i))
  inj := fun _ _ h => funext fun i => inj (List.map_inj_left.mp (array_inj h) i (listed i))

end Flat
end IntervalSums.Enumerate
