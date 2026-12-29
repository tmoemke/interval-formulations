/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceLayer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a grid and a verifier from the same source

The subdivision, header and comparison seed are shared by all uses
of the source. A query supplies the weights used in the search.
Changing those weights leaves the physical rows unchanged.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Finset Classical Labels Labels.Multi Anchor.Subdivision
  Anchor.Subdivision.Witness Comparison Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 2048

variable {m P d t l : ℕ} {Ω Z : Type} {k : Fin (Full.cap m)}

set_option genInjectivity false in
structure OriginData (T : Type) (P : ℕ) (Ω : Type) (k : Fin (Full.cap m)) where
  H : PhysicalHeader
  z : Ω → ℕ → ℝ
  g : Ω → ℝ
  W : ∀ ω, Witness (z ω) (D P k.val) (m-k.val/2) H.d H.f
    (perfect (m-k.val/2)).size (g ω) H.c
  hz : ∀ ω, Monotone (z ω)
  seed : T

abbrev Origin (P : ℕ) (Ω : Type) (k : Fin (Full.cap m)) :=
  OriginData (Seed (U P k.val) (pos_U P k.val)) P Ω k

structure Policy where
  R : Type
  fin : Fintype R
  α : R → ℝ
  u : R → ℝ

attribute [local instance] Policy.fin

namespace Origin
variable (A : Origin P Ω k) (p : Policy)

def headers : PhysicalHeaders m := ⟨fun _ _ => A.H,fun _ _ => A.H,fun _ _ _ => A.H⟩

abbrev vector (ω : Ω) :=
  (A.W ω).decoded (A.hz ω) p.α p.u A.seed ((A.W ω).reply (A.hz ω) p.α p.u A.seed)

def place (k : Fin (Full.cap m)) (t l : Fin (m+1)) : Source m :=
  ⟨k,.inr (.inr (t,l))⟩

variable (ht : t ≤ d) (hl : l ≤ d) (hd : d ≤ m-k.val/2)

def site (k : Fin (Full.cap m)) (ht : t ≤ d) (hl : l ≤ d) (hd : d ≤ m-k.val/2) :=
  place k ⟨t,Nat.lt_succ_of_le (ht.trans (hd.trans (Nat.sub_le _ _)))⟩ ⟨l,Nat.lt_succ_of_le (hl.trans (hd.trans (Nat.sub_le _ _)))⟩

def gridCell : CellRead P Ω Z A.headers (site k ht hl hd) where
  data := Holder.phys A.headers (site k ht hl hd) A.W A.hz A.seed
  read _ := active ((family m).grid k.val t l) A.H A.W A.hz A.seed (grid_pos ht hl hd)
    (keepAll _ A.H) (by simp) p.α p.u
  rest _ := observed ((family m).grid k.val t l) A.H A.W A.hz A.seed (grid_pos ht hl hd)
    (keepAll _ A.H) (by simp) p.α p.u

def grid : Layer m P Ω Z := Layer.single (A.gridCell p ht hl hd)

theorem fits : ((A.grid (Z := Z) p ht hl hd).atCell (site k ht hl hd)).Fits (2^d) t l := by
  rw [grid,Layer.single_at]
  intro z
  refine ⟨fun _ _ h => h,?_⟩
  intro K hK
  change K.card ≤ ((family m).grid k.val t l).selected - (∅ : Finset (Fin (perfect (m-k.val/2)).size)).card
  rw [card_empty,Nat.sub_zero]
  exact hK.trans (grid_room (Nat.pow_le_pow_right (by decide : 0 < 2) hd) t l)

theorem grid_mass (z : Z) (ω : Ω) : (A.grid p ht hl hd).weight z ω = 1 := by
  rw [grid,Layer.single_weight]
  rfl

theorem grid_value (z : Z) (ω : Ω) :
    (((A.grid p ht hl hd).atCell (site k ht hl hd)).read z).value ω = A.vector p ω := by
  rw [grid,Layer.single_at]
  rfl

abbrev top (k : Fin (Full.cap m)) : Source m := ⟨k,.inl ⟨0,Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩⟩

abbrev topRow (k : Fin (Full.cap m)) := (family m).up k.val ⟨0,Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)⟩

abbrev FullTrace := Verification (topRow k) A.H P k.val univ

theorem top_pos (k : Fin (Full.cap m)) : 0 < (topRow k).selected := Nat.two_pow_pos _

def actual (ω : Ω) : A.FullTrace :=
  (A.W ω).edgeTrace (A.hz ω) p.α p.u A.seed (perfect_scale (topRow k) (top_pos k))
    (full_cap _)

def topCell (take : Z → A.FullTrace) : CellRead P Ω Z A.headers (top k) where
  data := Holder.phys A.headers (top k) A.W A.hz A.seed
  read z := inspect (topRow k) A.H A.W A.hz A.seed p.α p.u (top_pos k) (full_cap _) (take z)
  rest z := inspectOnly (topRow k) A.H A.W A.hz A.seed p.α p.u (top_pos k) (full_cap _) (take z)

def watch (take : Z → A.FullTrace) : Layer m P Ω Z := Layer.single (A.topCell p take)

theorem watch_mass (take : Z → A.FullTrace) (z : Z) (ω : Ω) :
    (A.watch p take).weight z ω = if A.actual p ω = take z then 1 else 0 := by
  rw [watch,Layer.single_weight]
  exact inspect_weight (topRow k) A.H A.W A.hz A.seed p.α p.u (top_pos k) (full_cap _) _ ω

theorem predict (ω : Ω) : (A.actual p ω).proxyAt p.α p.u A.seed = A.vector p ω := by
  funext i
  exact (A.W ω).trace_proxy (A.hz ω) p.α p.u A.seed (perfect_scale (topRow k) (top_pos k))
    (full_cap _) i ((perfect _).subset_kept univ (mem_univ i))

end Origin
end
end IntervalSums.Upper.NamedKey.GridFit
