/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyCheck
public import IntervalSums.UniformKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two rational tests for a compressed header

The seed and both endpoint scripts are checked on the source side.
The target certifies just the common exponent and does not need
either script or the source endpoints.
-/
namespace IntervalSums.Upper.ShortHeader
open Uniform NamedKey NamedKey.ExpandedPositions TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M e : ℕ}

theorem point_eq (n : ℕ) (y : ℚ) :
    point n y = Site.number n y := by
  apply Fin.ext
  simp only [point,Site.number,Scale.Rational.floor_cast]

theorem accepted_points (s : SeedAt n m) (r : Replies n m)
    (ref : Fin e → Source m → ℝ) (x : FullKey n m M e) (j : Location m e) (v : ℚ)
    (hv : (v : ℝ) = reference ref (address j.1 j.2))
    (h : address (e := e) j.1 j.2 = none → x j.1 j.2 = none) :
    accepted s r v (x j.1 j.2) = true ↔
      ∀ b, Script.accepts s (r b) (points ref x (j,b)) := by
  rw [accepted_iff]
  apply forall_congr'
  intro b
  cases hj : address (e := e) j.1 j.2 with
  | none => simp only [points,hj,h hj,Option.map_none,Option.getD_none,point_eq,Rat.cast_zero]
  | some a =>
    rcases a with ⟨a,i⟩
    rw [hj] at hv
    cases hx : x j.1 j.2 <;>
      simp only [points,hj,hx,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
        point_eq,Rat.cast_zero,endpoint_eq,hv,reference]

def recorded (w : Code n m M) : Stub n m := (w.1,w.2.1,w.2.2.1)

def sourcePass (M : ℕ) (z : Stub n m) (tag : Tag m) (v l r : ℚ)
    (s : SeedAt n m) (e : Replies n m) : Bool :=
  let w := sourceCode n M tag v l r z.2.1.2.val
  decide (recorded w = z) && accepted s e v (some w)

def targetPass (z : Stub n m) (a b : ℚ) : Bool :=
  decide (max z.2.1.1.val (Enumerate.dyadic (b-a)) = z.2.1.2.val)

theorem coded_iff (M : ℕ) (z : Stub n m) (tag : Tag m) (v l r a b : ℚ)
    (s : SeedAt n m) (e : Replies n m) (hs : ((max (r-l) (b-a):ℚ):ℝ) ≤ 5*n) :
    let w := sourceCode n M tag v l r (Enumerate.dyadic (max (r-l) (b-a)))
    stub w = z ∧ accepted s e v (some w) = true ↔
      sourcePass M z tag v l r s e = true ∧ targetPass z a b = true := by
  have hf : Enumerate.dyadic (max (r-l) (b-a)) < Packets.digits n := by
    rw [Enumerate.dyadic_eq]
    exact exponent_bound hs
  have ho (f : ℕ) := own_eq n M tag v l r f ((Rat.cast_le.mpr (le_max_left ..)).trans hs)
  have he {f : ℕ} (h : recorded (sourceCode n M tag v l r f) = z) :
      z.2.1.1.val = Enumerate.dyadic (r-l) :=
    (congrArg (fun y : Stub n m => y.2.1.1.val) h.symm).trans (ho f)
  simp only [sourcePass,targetPass,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,h'⟩
    have hc : z.2.1.2.val = _ :=
      (congrArg (fun y : Stub n m => y.2.1.2.val) h.symm).trans (common_eq n M tag v l r hf)
    rw [hc,he h,← dyadic_max]
    exact ⟨⟨h,h'⟩,rfl⟩
  rintro ⟨⟨h,h'⟩,hc⟩
  rw [he h,← dyadic_max] at hc
  rw [hc]
  exact ⟨h,h'⟩

end IntervalSums.Upper.ShortHeader

namespace IntervalSums.Upper.ShortHeader.Query
open Uniform NamedKey NamedKey.ExpandedPositions

variable {n m M : ℕ}

def compressed (M : ℕ) (T : ℕ → ℚ) (v : ℚ) (s : SeedAt n m) (e : Replies n m) :
    Option (Stub n m) → Query m
  | none => empty m (accepted (M := M) s e v none)
  | some z =>
    ⟨false,fun tag l r => sourcePass M z tag v (T l) (T r) s e,
      fun a b => targetPass z (T a) (T b)⟩

theorem compressed_missing (M : ℕ) (T : ℕ → ℚ) (v : ℚ) (s : SeedAt n m) (e : Replies n m)
    (z : Option (Stub n m)) :
    (compressed M T v s e z).missing = true ↔
      none = z ∧ accepted (M := M) s e v none = true := by
  cases z <;> simp [compressed,empty]

variable {r : ℕ} {Ω : Type} (p : Placement n m r Ω) (b : Fin r) (i : Source m) (ω : Ω)
    (T : ℕ → ℚ) (ht : ∀ t, (T t : ℝ) = p.coord b i t)
    {w : Bool} (hw : p.mode = .ordinary w)

include ht hw in
theorem compressed_iff (M : ℕ) (s : SeedAt n m) (e : Replies n m) (z : Option (Stub n m)) :
    (compressed M T (T (p.ref b i)) s e z).applyTo (p.block ω b i) = true ↔
      (p.choose M ω (position b i) i.1).map stub = z ∧
        accepted s e (T (p.ref b i)) (p.choose M ω (position b i) i.1) = true := by
  cases ha : p.block ω b i with
  | none =>
    rw [p.vacant b i ω M ha]
    exact compressed_missing ..
  | some a =>
    rw [p.at_source b i ω a ha T ht hw M]
    cases z with
    | none => simp [compressed,empty,applyTo]
    | some z =>
      simp only [compressed,applyTo,Option.map_some,Option.getD_some,Bool.and_eq_true,
        Option.some.injEq]
      exact (coded_iff M z a.tag _ _ _ _ _ s e (p.slot_bound b i a T ht)).symm

end IntervalSums.Upper.ShortHeader.Query
