/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleChoice
public import IntervalSums.GramRationalTranscript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The four-state neighbor search with input-dependent factors -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram ReaderData

variable {ι : Type} {R : ι → ℕ} {x y : ι → Tape}
    {T Q : ι → Type} {e : (i : ι) → T i → Tape}
    {f : (i : ι) → Q i → Tape} {qs : (i : ι) → Input (Q i)}
    {A : (i : ι) → Automaton (T i) (Q i)}

open Automaton
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def seekName := pairKey flag flag

theorem seekName_inj : Function.Injective seekName :=
  Catalog.pair_inj Listing.bits.inj Listing.bits.inj

section
variable {J : Type} [Fintype J] {j : ι → J} {key : J → Tape} {v : ι → ℚ}

theorem finiteWeight (hj : PT R x (fun i => key (j i))) (hin : Function.Injective key)
    (hv : PT R x (fun i => ratField (v i))) (f : J → ℚ → ℚ)
    (hf : ∀ a z, (if f a 0 = f a 1 then f a 0 else z) = f a z) :
    PT R x (fun i => ratField (f (j i) (v i))) := by
  have t := hj.fixedMap hin (fun a => [decide (f a 0 = f a 1)])
  exact (t.decRat (hj.fixedMap hin (fun a => ratField (f a 0))) hv).eq
    (fun _ => congrArg ratField (hf _ _))

end

def seekBase (b : SeekState) (v : ℚ) := Automaton.seek b.1 (fun _ : Unit => b.2) (fun _ => v)

theorem seekLeaf {b q : ι → SeekState} {v : ι → ℚ}
    (hb : PT R x (fun i => seekName (b i))) (hq : PT R x (fun i => seekName (q i)))
    (hv : PT R x (fun i => ratField (v i))) :
    PT R x (fun i => ratField ((seekBase (b i) (v i)).leaf () (q i))) := by

  apply finiteWeight (j := fun i => (b i,q i)) (hb.pair hq) (Catalog.pair_inj seekName_inj
    seekName_inj) hv (fun a z => (seekBase a.1 z).leaf () a.2)
  rintro ⟨⟨_,_|_⟩,⟨_|_,_|_⟩⟩ z <;> rfl

theorem seekUnary {b q a : ι → SeekState} {v : ι → ℚ}
    (hb : PT R x (fun i => seekName (b i))) (hq : PT R x (fun i => seekName (q i)))
    (ha : PT R x (fun i => seekName (a i))) (hv : PT R x (fun i => ratField (v i))) :
    PT R x (fun i => ratField ((seekBase (b i) (v i)).unary () (q i) (a i))) := by
  apply finiteWeight (j := fun i => (b i,q i,a i)) (hb.pair (hq.pair ha))
    (Catalog.pair_inj seekName_inj (Catalog.pair_inj seekName_inj seekName_inj)) hv
    (fun a z => (seekBase a.1 z).unary () a.2.1 a.2.2)
  rintro ⟨⟨_,_|_⟩,⟨_|_,_|_⟩,⟨_|_,_|_⟩⟩ z <;> rfl

theorem seekSplit {b q a r : ι → SeekState} {v : ι → ℚ}
    (hb : PT R x (fun i => seekName (b i))) (hq : PT R x (fun i => seekName (q i)))
    (ha : PT R x (fun i => seekName (a i))) (hr : PT R x (fun i => seekName (r i)))
    (hv : PT R x (fun i => ratField (v i))) :
    PT R x (fun i => ratField ((seekBase (b i) (v i)).split () (q i) (a i) (r i))) := by

  apply finiteWeight (j := fun i => (b i,q i,a i,r i)) (hb.pair (hq.pair (ha.pair hr)))
    (Catalog.pair_inj seekName_inj (Catalog.pair_inj seekName_inj
      (Catalog.pair_inj seekName_inj seekName_inj))) hv
    (fun a z => (seekBase a.1 z).split () a.2.1 a.2.2.1 a.2.2.2)
  rintro ⟨⟨b,t⟩,⟨_|_,_|_⟩,⟨_|_,_|_⟩,⟨_|_,_|_⟩⟩ z <;>
    first | rfl | cases b <;> cases t <;> rfl

variable {r : ι → Bool} {p : (i : ι) → T i → Bool} {g : (i : ι) → T i → ℚ}

theorem Prepared.seek (hr : PT R x (fun i => [r i]))
    (hp : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (t : (i : κ) → T (ix i)),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => e (ix i) (t i)) →
      PT (R ∘ ix) y (fun i => [p (ix i) (t i)])) (hg : Observe R x e g) :
    Prepared R x e (fun i => Automaton.seek (r i) (p i) (g i)) := by
  refine ⟨fun _ => prodOrder flags flags,fun _ => seekName,?_⟩
  constructor
  · exact fun _ => seekName_inj
  · exact PT.const hr.input _
  · intro κ ix y q hy hq
    exact hq.fixedMap seekName_inj (fun a => ratField (if a = (true,true) then 1 else 0))
  · intro κ ix y t q hy ht hq
    have hu := (hy.comp (hr.pull ix)).pair (hp ix y t hy ht)
    exact seekLeaf (b := fun i => (r (ix i),p (ix i) (t i))) hu hq (hg ix y t hy ht)
  · intro κ ix y t q a hy ht hq ha
    have hu := (hy.comp (hr.pull ix)).pair (hp ix y t hy ht)
    exact seekUnary (b := fun i => (r (ix i),p (ix i) (t i))) hu hq ha (hg ix y t hy ht)

  · intro κ ix y t q a b hy ht hq ha hb
    have hu := (hy.comp (hr.pull ix)).pair (hp ix y t hy ht)
    exact seekSplit (b := fun i => (r (ix i),p (ix i) (t i))) hu hq ha hb (hg ix y t hy ht)

end IntervalSums.Machine.Single
