/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointTests
public import IntervalSums.SignedApprox

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size of the record coordinates used in the signed formulation

Headers and seeds are fixed before reading a row. The same allocation
serves every raw assignment for these headers. The coordinates here
are exactly the compact coordinates from the list test, summed over
the possible choices of headers and seeds.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Mixed Lower
noncomputable section

set_option synthInstance.maxSize 2048

abbrev Context (n m P r : ℕ) := ShortHeader.Family n m P r × PhysicalSeeds m P

variable {n m P r : ℕ} (F : Context n m P r → AllocationFamily m)
    (H : Context n m P r → PhysicalHeaders m)

abbrev Catalogue :=
  Σ i : Context n m P r, Compact (F i) (H i) n P r

def context (u : Index n m P r) : Context n m P r := (u.1.1.1,u.2)

def unpack (u : PhysicalCatalogue P (F ∘ context) (H ∘ context)) : Catalogue F H :=
  ⟨context u.1,(u.1.1.1.2,u.1.1.2),u.2⟩

def encodeRecord (u : Catalogue F H) : PhysicalCatalogue P (F ∘ context) (H ∘ context) :=
  ⟨(((u.1.1,u.2.1.1),u.2.1.2),u.1.2),u.2.2⟩

theorem encodeRecord_inj : Function.Injective (encodeRecord F H) :=
  Function.LeftInverse.injective (g := unpack F H) (fun _ => rfl)

instance finiteCatalogue : Finite (Catalogue F H) := by
  letI : ∀ i, Finite ((F i).PhysicalRows P (H i)) := fun i =>
    (F i).physical_finite _ _
  unfold Catalogue Compact Slots RawKey.Eight Eight
  infer_instance

abbrev Data (Ω : Type) := ∀ i, Ω → Compact (F i) (H i) n P r → ℝ

variable {Ω : Type}

def flatten (M : Data F H Ω) (ω : Ω) (u : Catalogue F H) := M u.1 ω u.2

theorem component [Fintype Ω] (M : Data F H Ω) (i : Context n m P r) {f : Ω → ℝ}
    (h : Signed.Observable (M i) f) : Signed.Observable (flatten F H M) f :=
  fun p hp => h p (fun c => hp ⟨i,c⟩)

/-- The number of header families may depend on the resolution exponent. -/
def IndexBound (a e : ℕ) (r : ℕ → ℕ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : Index n (height a Q) (moment p n Q) (r (height a Q)) → AllocationFamily (height a Q))
        (H : Index n (height a Q) (moment p n Q) (r (height a Q)) → PhysicalHeaders (height a Q)),
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C

def CatalogueBound (a e : ℕ) (r : ℕ → ℕ) : Prop :=
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : Context n (height a Q) (moment p n Q) (r (height a Q)) → AllocationFamily (height a Q))
        (H : Context n (height a Q) (moment p n Q) (r (height a Q)) → PhysicalHeaders (height a Q)),
      (Nat.card (Catalogue F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C

theorem catalogue_size_of_bound {a e : ℕ} {r : ℕ → ℕ} (hb : IndexBound a e r) :
    CatalogueBound a e r := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,?_⟩
  intro p n N Q hn hN hQ h F H
  letI : ∀ i, Finite ((F i).PhysicalRows (moment p n Q) (H i)) := fun i =>
    (F i).physical_finite _ _
  letI : ∀ i, Finite (((F ∘ context) i).PhysicalRows (moment p n Q) ((H ∘ context) i)) :=
    fun i => (F (context i)).physical_finite _ _
  apply le_trans _ (hC p n N Q hn hN hQ h (F ∘ context) (H ∘ context))
  exact pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ (encodeRecord_inj F H))) e

theorem catalogue_size (a r e : ℕ) : CatalogueBound a e (fun _ => r) :=
  catalogue_size_of_bound (size a r e)

end
end IntervalSums.Upper.NamedKey
