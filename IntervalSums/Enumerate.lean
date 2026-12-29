/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable complete lists

A visit counts generation of an elementary list entry, a pair, or an
application of a map or filter to an entry. Thus even a rejected candidate
is counted. Arithmetic and tests inside a map require separate bounds.
-/
namespace IntervalSums

structure Enumeration (α : Type) where
  entries : List α
  visits : ℕ
  nodup : entries.Nodup
  listed : ∀ a, a ∈ entries

namespace Enumeration

variable {α β : Type}

theorem length (a : Enumeration α) [Fintype α] :
    a.entries.length = Fintype.card α := by
  classical
  have he : a.entries.toFinset = Finset.univ := by ext; simp [a.listed]
  rw [← List.toFinset_card_of_nodup a.nodup,he,Finset.card_univ]

def fins (n : ℕ) : Enumeration (Fin n) where
  entries := List.finRange n
  visits := n
  nodup := List.nodup_finRange n
  listed := List.mem_finRange

def bools : Enumeration Bool where
  entries := [false,true]
  visits := 2
  nodup := by decide
  listed := by decide

def prod (a : Enumeration α) (b : Enumeration β) : Enumeration (α × β) where
  entries := a.entries ×ˢ b.entries
  visits := a.visits + b.visits + a.entries.length * b.entries.length
  nodup := a.nodup.product b.nodup
  listed := fun p => List.mem_product.mpr ⟨a.listed p.1,b.listed p.2⟩

def map (a : Enumeration α) (f : α → β) (hf : Function.Bijective f) : Enumeration β where
  entries := a.entries.map f
  visits := a.visits + a.entries.length
  nodup := a.nodup.map hf.1
  listed := by
    intro b
    obtain ⟨z,rfl⟩ := hf.2 b
    exact List.mem_map.mpr ⟨z,a.listed z,rfl⟩

def filterMap (a : Enumeration α) (f : α → Option β)
    (inj : ∀ x y b, f x = some b → f y = some b → x = y)
    (onto : ∀ b, ∃ x, f x = some b) : Enumeration β where
  entries := a.entries.filterMap f
  visits := a.visits + a.entries.length
  nodup := a.nodup.filterMap inj
  listed := by
    intro b
    obtain ⟨x,hx⟩ := onto b
    exact List.mem_filterMap.mpr ⟨x,a.listed x,hx⟩

def option (a : Enumeration α) : Enumeration (Option α) where
  entries := none :: a.entries.map some
  visits := a.visits + a.entries.length + 1
  nodup := List.nodup_cons.mpr ⟨by simp,a.nodup.map (fun _ _ h => Option.some.inj h)⟩
  listed := by
    intro x
    cases x <;> simp [a.listed]

theorem prod_visits (a : Enumeration α) (b : Enumeration β) [Fintype α] [Fintype β] :
    (a.prod b).visits = a.visits + b.visits + Fintype.card α * Fintype.card β := by
  simp only [prod,length]

theorem option_visits (a : Enumeration α) [Fintype α] :
    a.option.visits = a.visits + Fintype.card α + 1 := by
  simp only [option,length]

end Enumeration
end IntervalSums
