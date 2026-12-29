/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketPolicyGate
public import IntervalSums.PacketVerifierDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The same distance at both sides of a comparison

Crossing a boundary between consecutive rank blocks exchanges the
two directional records. This also covers the padded value when
there is no retained record.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical
noncomputable section

private theorem flip_record {H h K x d : ℕ} :
    Shift.Records H h K (x * 2^h) true d ↔
      Shift.Records H h K ((x+1) * 2^h) false d := by
  have he (i : ℕ) : x % 2^i = Shift.mask true i ↔ (x+1) % 2^i = Shift.mask false i := by
    change x % 2^i = 2^i-1 ↔ (x+1) % 2^i = 0
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact Nat.mod_eq_sub_iff Nat.zero_lt_one (Nat.two_pow_pos i)
  simp only [Shift.Records,Nat.mul_div_cancel _ (Nat.two_pow_pos h),ne_eq,he]

private theorem flip_lookup (H m h x : ℕ) :
    lookup H m h (Turns.memory _ x) true = lookup H m h (Turns.memory _ (x+1)) false := by
  by_cases hp : 0 < (lookup H m h (Turns.memory _ x) true).val
  · have he := lookup_record _ (flip_record.mp (lookup_positive_record hp))
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h)] at he
    exact he.symm
  by_cases hq : 0 < (lookup H m h (Turns.memory _ (x+1)) false).val
  · have he := lookup_record _ (flip_record.mpr (lookup_positive_record hq))
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos h)] at he
    exact he
  exact Fin.ext (by omega)

theorem lookup_opposite (H m h : ℕ) {x y : ℕ} {a : Bool}
    (hne : if a then x+1 = y else y+1 = x) :
    lookup H m h (Turns.memory _ x) a = lookup H m h (Turns.memory _ y) (!a) := by
  cases a
  · change y+1 = x at hne
    subst x
    exact (flip_lookup H m h y).symm
  change x+1 = y at hne
  subst y
  exact flip_lookup H m h x

end
end IntervalSums.Upper.NamedKey.PatternRoles

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)
    {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}

local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "kid" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "site" => placement P V hε hε' (Packet.tuple (pkg)) μ hμ weighted hn m

include H

theorem source_opposite (ht : 0 < T.count t) (hu : 0 < T.count u)
    (hlt : (src (pkg).tuple).2 ≠ none) (hlu : (src (kid).tuple).2 ≠ none)
    (hh : (kid).height = (pkg).height) {a : Bool}
    (hne : if a then H.blockIndex t + 1 = H.blockIndex u else H.blockIndex u + 1 = H.blockIndex t) :
    sourceDistance P V m (kid).tuple (kid).height (some a) =
      distances P V m (pkg).tuple (pkg).height a := by
  change distances P V m (kid).tuple (kid).height (!a) = _
  rw [H.forecast_lookup u hu hlu,H.forecast_lookup t ht hlt,hh]
  exact (lookup_opposite _ _ _ hne).symm

end VerifierTree
end
end IntervalSums.TurnRead.Physical
