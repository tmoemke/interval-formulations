/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadyCode
public import IntervalSums.BlockOrigin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The header at one occupied source

Once the reference and the two physical intervals are known, the
rational source code equals the actual packed entry. The equality
uses normalization and thus holds for the code itself, including
the displacement at the first two dyadic intervals.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open ShortHeader

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M e : ℕ} {Ω : Type} (p : Placement n m e Ω)
    (b : Fin e) (i : Source m) (ω : Ω)

local notation "v₀" => p.coord b i (p.ref b i)

theorem at_slot (M : ℕ) :
    p.choose M ω (position b i) i.1 =
      (p.block ω b i).map (fun a =>
        p.mode.recode (p.height b i) v₀ (recover n M v₀
          (absolute M a.tag (p.coord b i a.source.lo) (p.coord b i (a.source.hi+1))
            (a.span (p.coord b i))))) := by
  rw [choose,EndpointMode.encode,address_position,pack_at]
  simp only [entry,Option.map_map,Function.comp_def,Touching.view]

theorem vacant (M : ℕ) (h : p.block ω b i = none) :
    p.choose M ω (position b i) i.1 = none := by rw [at_slot,h,Option.map_none]

variable (a : Touching n i.1 (p.ref b i)) (ha : p.block ω b i = some a)
    (T : ℕ → ℚ) (ht : ∀ t, (T t : ℝ) = p.coord b i t)
    {w : Bool} (hw : p.mode = .ordinary w)
local notation "l" => T a.source.lo
local notation "r" => T (a.source.hi+1)
local notation "s" => T a.target.lo
local notation "t" => T (a.target.hi+1)
local notation "v" => T (p.ref b i)

include ht in
theorem slot_bound : ((max (r-l) (t-s):ℚ):ℝ) ≤ 5*n := by
  have bound (X : Marks.Block) (h : X.hi ≤ n) :
      p.coord b i (X.hi+1) - p.coord b i X.lo ≤ 5*n := by
    have mono := (p.sep b i).strict.monotone
    exact (sub_le_self _ ((p.zero b i).trans (mono (Nat.zero_le _)))).trans
      ((mono (Nat.succ_le_succ h)).trans (p.stop b i))
  simp only [Rat.cast_max,Rat.cast_sub,ht]
  exact max_le (bound a.source a.source_bound) (bound a.target a.target_bound)

include ha ht hw

theorem at_source (M : ℕ) :
    p.choose M ω (position b i) i.1 = some (sourceCode n M a.tag v l r
      (Enumerate.dyadic (max (r-l) (t-s)))) := by
  rw [at_slot,ha,Option.map_some,hw,sourceCode_eq]
  simp only [EndpointMode.recode,Touching.span,Rat.cast_max,Rat.cast_sub,ht]

theorem at_source_iff (z : ShortHeader.Code n m M) :
    some z = p.choose M ω (position b i) i.1 ↔
      z = sourceCode n M a.tag v l r z.2.1.2.val ∧
        max z.2.1.1.val (Enumerate.dyadic (t-s)) = z.2.1.2.val := by
  rw [at_source p b i ω a ha T ht hw,Option.some.injEq,sourceCode_eq]
  exact separated_iff _ _ _ _ _ _ _ (slot_bound p b i a T ht)

end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
