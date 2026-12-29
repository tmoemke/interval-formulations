/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleBasic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing an automaton by reading its coordinate

The shape and the state names of the chosen reader may differ between
branches, as do the types of its states.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

variable {b : ι → Bool}

theorem Fixed.select (hflag : PT R x (fun i => [b i]))
    (hf : Fixed (fun z : {i // b i = false} => R z) (fun z => x z)
      (fun z => e z) (fun z => A z) (fun z => qs z) (fun z => f z))
    (hyes : Fixed (fun z : {i // b i = true} => R z) (fun z => x z)
      (fun z => e z) (fun z => A z) (fun z => qs z) (fun z => f z)) :
    Fixed R x e A qs f := by
  constructor
  · intro i
    cases hi : b i with
    | false => exact hf.inj ⟨i,hi⟩
    | true => exact hyes.inj ⟨i,hi⟩
  · exact hflag.split hf.states hyes.states
  · intro κ ix y q hy hq
    apply (hy.comp (hflag.pull ix)).split
    · exact hf.final (fun z : {i // b (ix i) = false} => ⟨ix z.val,z.property⟩) _ (fun z => q z.val)
        (hy.pull Subtype.val) (hq.pull Subtype.val)
    · exact hyes.final (fun z : {i // b (ix i) = true} => ⟨ix z.val,z.property⟩) _ (fun z => q z.val)
        (hy.pull Subtype.val) (hq.pull Subtype.val)
  · intro κ ix y t q hy ht hq
    apply (hy.comp (hflag.pull ix)).split
    · exact hf.leaf (fun z : {i // b (ix i) = false} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val)
    · exact hyes.leaf (fun z : {i // b (ix i) = true} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val)
  · intro κ ix y t q a hy ht hq ha
    apply (hy.comp (hflag.pull ix)).split
    · exact hf.unary (fun z : {i // b (ix i) = false} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val) (fun z => a z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val) (ha.pull Subtype.val)
    · exact hyes.unary (fun z : {i // b (ix i) = true} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val) (fun z => a z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val) (ha.pull Subtype.val)
  · intro κ ix y t q a c hy ht hq ha hb
    apply (hy.comp (hflag.pull ix)).split
    · exact hf.split (fun z : {i // b (ix i) = false} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val) (fun z => a z.val) (fun z => c z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val) (ha.pull Subtype.val) (hb.pull Subtype.val)
    · exact hyes.split (fun z : {i // b (ix i) = true} => ⟨ix z.val,z.property⟩) _ (fun z => t z.val) (fun z => q z.val) (fun z => a z.val) (fun z => c z.val)
        (hy.pull Subtype.val) (ht.pull Subtype.val) (hq.pull Subtype.val) (ha.pull Subtype.val) (hb.pull Subtype.val)

theorem Prepared.select (hflag : PT R x (fun i => [b i]))
    (hf : Prepared (fun z : {i // b i = false} => R z) (fun z => x z)
      (fun z => e z) (fun z => A z))
    (ht : Prepared (fun z : {i // b i = true} => R z) (fun z => x z)
      (fun z => e z) (fun z => A z)) :
    Prepared R x e A := by
  obtain ⟨q,f,h⟩ := hf
  obtain ⟨r,g,v⟩ := ht
  let l : (i : ι) → Input (Q i) :=
    fun i => if a : b i = false then q ⟨i,a⟩ else r ⟨i,Bool.eq_true_of_not_eq_false a⟩
  let k : (i : ι) → Q i → Tape :=
    fun i => if a : b i = false then f ⟨i,a⟩ else g ⟨i,Bool.eq_true_of_not_eq_false a⟩
  refine ⟨l,k,Fixed.select hflag ?_ ?_⟩
  · have eq (z : {i // b i = false}) : l z.val = q z := dif_pos z.property
    have ek (z : {i // b i = false}) : k z.val = f z := dif_pos z.property
    simp only [eq,ek]
    exact h
  · have eq (z : {i // b i = true}) : l z.val = r z :=
      dif_neg (by simp [z.property])
    have ek (z : {i // b i = true}) : k z.val = g z :=
      dif_neg (by simp [z.property])
    simp only [eq,ek]
    exact v

end IntervalSums.Machine.Single
