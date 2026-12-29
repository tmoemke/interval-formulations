/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyProbe

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separable tests for physical slots

The two predicates receive half-open physical intervals. An unassigned
slot uses the specified Boolean answer, including any endpoint checks
that a compressed request may impose there.
-/
namespace IntervalSums.Upper.ShortHeader
open NamedKey NamedKey.ExpandedPositions

structure Query (m : ℕ) where
  missing : Bool
  source : Tag m → ℕ → ℕ → Bool
  target : ℕ → ℕ → Bool

namespace Query
variable {n m M : ℕ} {k : Fin (Full.cap m)} {t : ℕ}

def applyTo (q : Query m) (a : Option (Touching n k t)) :=
  (a.map fun v => q.source v.tag v.source.lo (v.source.hi+1) &&
    q.target v.target.lo (v.target.hi+1)).getD q.missing

def empty (m : ℕ) (b : Bool) : Query m :=
  ⟨b,fun _ _ _ => false,fun _ _ => false⟩

def exactCode (T : ℕ → ℚ) (v : ℚ) : Option (Code n m M) → Query m
  | none => empty m true
  | some z =>
    ⟨false,fun tag l r =>
        decide (z = sourceCode n M tag v (T l) (T r) z.2.1.2.val),
      fun a b => decide (max z.2.1.1.val (Enumerate.dyadic (T b-T a)) = z.2.1.2.val)⟩

theorem exactCode_missing (T : ℕ → ℚ) (v : ℚ) (z : Option (Code n m M)) :
    (exactCode T v z).missing = true ↔ z = none := by
  cases z <;> simp [exactCode,empty]

variable {e : ℕ} {Ω : Type} (p : Placement n m e Ω) (b : Fin e) (i : Source m) (ω : Ω)
    (T : ℕ → ℚ) (ht : ∀ t, (T t : ℝ) = p.coord b i t)
    {w : Bool} (hw : p.mode = .ordinary w)

include ht hw in
theorem exactCode_iff (z : Option (Code n m M)) :
    (exactCode T (T (p.ref b i)) z).applyTo (p.block ω b i) = true ↔
      z = p.choose M ω (position b i) i.1 := by
  cases ha : p.block ω b i with
  | none =>
    rw [p.vacant b i ω M ha]
    exact exactCode_missing ..
  | some a =>
    cases z with
    | none => simp [exactCode,empty,applyTo,p.at_source b i ω a ha T ht hw M]
    | some z =>
      simp only [exactCode,applyTo,Option.map_some,Option.getD_some,Bool.and_eq_true,
        decide_eq_true_eq]
      exact (p.at_source_iff b i ω a ha T ht hw z).symm

end Query
end IntervalSums.Upper.ShortHeader

namespace IntervalSums.Upper.NamedKey.ExpandedPositions
variable {n m M e : ℕ} {Ω : Type}

theorem address_inverse {j : Fin (width e m)} {k : Fin (Full.cap m)}
    {b : Fin e} {i : Source m} (h : address j k = some (b,i)) :
    (j,k) = (position b i,i.1) := by
  have he : ¬∀ a, index e k a ≠ j := by
    intro hh
    rw [(unused j k).mpr hh] at h
    contradiction
  push Not at he
  obtain ⟨⟨a,u⟩,rfl⟩ := he
  have hu := Option.some.inj ((address_position a (⟨k,u⟩ : Source m)).symm.trans h)
  cases hu
  rfl

theorem Placement.unused (p : Placement n m e Ω) (ω : Ω)
    {j : Fin (width e m)} {k : Fin (Full.cap m)} (h : address (e := e) j k = none) :
    p.choose M ω j k = none := by
  rw [Placement.choose,EndpointMode.encode,h]

end IntervalSums.Upper.NamedKey.ExpandedPositions
