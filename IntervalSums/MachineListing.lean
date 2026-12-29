/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalogFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating a nonempty finite alphabet

The size premise concerns the number of final values. Nonemptiness
ensures that this premise suffices at every intermediate product.
In particular, the range command may take its limit in binary.
-/
namespace IntervalSums.Machine

structure Listing (A : Type) where
  values : Enumeration A
  code : A → Tape
  inj : Function.Injective code
  pos : 0 < values.entries.length

namespace Listing
open Catalog

section Codes
variable {A B : Type} {n : ℕ}

def input (v : Listing A) : Enumerate.Input A :=
  ⟨v.values.entries,v.values.nodup,v.values.listed⟩

def tape (v : Listing A) := table v.code v.values.entries

def count (v : Listing A) := v.values.entries.length

theorem count_eq (v : Listing A) [Fintype A] : v.count = Fintype.card A := v.values.length

theorem count_nat (v : Listing A) [Finite A] : v.count = Nat.card A := by
  letI := Fintype.ofFinite A
  rw [count_eq,Nat.card_eq_fintype_card]

def fins (n : ℕ) (h : 0 < n) : Listing (Fin n) :=
  ⟨Enumeration.fins n, fin, fin_inj, (Enumeration.Bounded.fins h).pos⟩

def bits : Listing Bool :=
  ⟨Enumeration.bools,fun b => [b],by intro a b; simp,by decide⟩

def prod (v : Listing A) (w : Listing B) : Listing (A × B) where
  values := v.values.prod w.values
  code := pairKey v.code w.code
  inj := pair_inj v.inj w.inj
  pos := by simpa only [Enumeration.prod,List.length_product] using Nat.mul_pos v.pos w.pos

def option (v : Listing A) : Listing (Option A) where
  values := v.values.option
  code := opt v.code
  inj := opt_inj v.inj
  pos := Nat.succ_pos _

def rename (v : Listing A) (e : A ≃ B) : Listing B where
  values := v.values.map e e.bijective
  code := fun a => v.code (e.symm a)
  inj := v.inj.comp e.symm.injective
  pos := by simpa only [Enumeration.map,List.length_map] using v.pos

theorem pi_pos {F : Fin n → Type} (v : ∀ i, Listing (F i)) :
    0 < (Enumeration.pi (fun i => (v i).values)).entries.length := by
  induction n with
  | zero => exact Nat.succ_pos _
  | succ n ih =>
    rw [Enumeration.pi]
    simp only [Enumeration.map,Enumeration.prod,List.length_map,List.length_product]
    exact Nat.mul_pos (v 0).pos (ih (fun i => v i.succ))

def pi {F : Fin n → Type} (v : ∀ i, Listing (F i)) : Listing (∀ i, F i) where
  values := Enumeration.pi (fun i => (v i).values)
  code := vec (fun i => (v i).code)
  inj := vec_inj (fun i => (v i).inj)
  pos := pi_pos v

def power (v : Listing A) (n : ℕ) := pi (fun _ : Fin n => v)

def grid (v : Listing A) (a b : ℕ) : Listing (Fin a × Fin b → A) :=
  ((v.power b).power a).rename
    ⟨Function.uncurry,Function.curry,fun _ => rfl,fun _ => rfl⟩

theorem rename_tape (v : Listing A) (e : A ≃ B) : (v.rename e).tape = v.tape := by
  simp [tape,rename,Enumeration.map,table,Function.comp_def]

end Codes

variable {ι : Type} {R n a b : ι → ℕ} {x : ι → Tape}
    {A B : ι → Type} {v : (i : ι) → Listing (A i)} {w : (i : ι) → Listing (B i)}

def Generates (R : ι → ℕ) (x : ι → Tape) (v : (i : ι) → Listing (A i)) : Prop :=
  Bound R (fun i => (v i).count) → PT R x (fun i => (v i).tape)

theorem Generates.build (hv : Generates R x v) (hb : Bound R (fun i => (v i).count)) :
    PT R x (fun i => table (v i).code (v i).input.data) := hv hb

theorem Generates.fixed (hx : Short R x) {U : Type} (u : Listing U) :
    Generates R x (fun _ => u) := fun _ => PT.const hx _

theorem Generates.fins (h : ∀ i, 0 < n i) (hn : PT R x (fun i => field (n i))) :
    Generates R x (fun i => Listing.fins (n i) (h i)) :=
  fun hb => (hn.ticksNat (hb.mono (by intro i; simp [count,Listing.fins,Enumeration.fins]))).finRows

theorem Generates.prod (hv : Generates R x v) (hw : Generates R x w) :
    Generates R x (fun i => (v i).prod (w i)) := by
  intro hb
  have he : Bound R (fun i => ((v i).values.prod (w i).values).entries.length) := hb
  have f := hv.build (leftLength he (fun i => (w i).pos))
  have g := hw.build (rightLength he (fun i => (v i).pos))
  exact f.depProduct g

theorem Generates.option (hv : Generates R x v) :
    Generates R x (fun i => (v i).option) := by
  intro hb
  have h : Bound R (fun i => (v i).count) :=
    hb.mono (by intro i; simp [count,Listing.option,Enumeration.option])
  exact (hv.build h).optionRows

theorem Generates.rename (hv : Generates R x v) (e : (i : ι) → A i ≃ B i) :
    Generates R x (fun i => (v i).rename (e i)) := by
  intro hb
  have h : Bound R (fun i => (v i).count) :=
    hb.mono (by intro i; simp [count,Listing.rename,Enumeration.map])
  exact (hv h).eq (fun i => ((v i).rename_tape (e i)).symm)

theorem Generates.power (hv : Generates R x v) (hn : PT R x (fun i => ticks (n i)))
    (hp : ∀ i, 0 < n i) : Generates R x (fun i => (v i).power (n i)) := by
  intro hb
  exact power_pt (fun i => (v i).values) (fun i => (v i).code) hn hp
    (fun i => ((v i).power (n i)).pos) hb hv

theorem Generates.grid (hv : Generates R x v) (ha : PT R x (fun i => ticks (a i)))
    (hb : PT R x (fun i => ticks (b i))) (hp : ∀ i, 0 < a i) (hq : ∀ i, 0 < b i) :
    Generates R x (fun i => (v i).grid (a i) (b i)) :=
  ((hv.power hb hq).power ha hp).rename
    (fun _ => ⟨Function.uncurry,Function.curry,fun _ => rfl,fun _ => rfl⟩)

end Listing
end IntervalSums.Machine
