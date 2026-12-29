/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateTarget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The actual supplemental alphabets fit the proposal counts
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate
noncomputable section

set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

variable {n m M N u H : ℕ} {S A I Z : Type} [Fintype I]

private theorem physical (M : ℕ) (tag : ShortHeader.Tag m) (l r s : ℝ) :
    ∃ c : Anchor.Subdivision.Slice.Rational.Cell,
      ((ShortHeader.absolute M tag l r s).physical M).c = c.real := by
  let f := Grid.exponent s
  let z := ⌊l/Grid.width s⌋₊
  refine ⟨⟨(z:ℚ)*2^f,2^(f+1),by positivity⟩,?_⟩
  simp [ShortHeader.View.physical,ShortHeader.absolute,
    Anchor.Subdivision.Slice.Rational.Cell.real,z,f,Grid.origin,Grid.width]

private theorem raw_covered (n : ℕ) (d : Fin (IntervalSums.Full.cap m)) (M : ℕ)
    (W : PhysicalHeader) (hc : ∃ c : Anchor.Subdivision.Slice.Rational.Cell, W.c = c.real) :
    Nat.card (Origin.RawColumns d M W) ≤ candidates false n M d W + 1 := by
  obtain ⟨c,hc⟩ := hc
  rcases W with ⟨L,f,C⟩
  change C = c.real at hc
  subst C
  exact (Raw.raw_candidates d M L f c).trans (Nat.le_succ _)

private theorem small_covered (n : ℕ) (d : Fin (IntervalSums.Full.cap m)) (M : ℕ)
    (W : PhysicalHeader) (hc : ∃ c : Anchor.Subdivision.Slice.Rational.Cell, W.c = c.real) :
    Nat.card (Origin.SmallRaw n d M W) ≤ candidates true n M d W + 1 := by
  obtain ⟨c,hc⟩ := hc
  rcases W with ⟨L,f,C⟩
  change C = c.real at hc
  subst C
  exact (Raw.compressed_candidates d M L f c n).trans (Nat.le_succ _)

theorem site_members (m M : ℕ) (Y : Heights n I H) :
    Nat.card (SiteColumns m M Y) ≤ siteWork false m M Y := by
  rw [SiteColumns,Nat.card_sigma]
  refine sum_le_sum fun G _ => ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (Nat.le_succ _) (raw_covered n G.d M (G.Header Y M)
    (physical M _ _ _ _))

theorem small_members (m M : ℕ) (Y : Heights n I H) :
    Nat.card (SmallSites m M Y) ≤ siteWork true m M Y := by
  rw [SmallSites,Nat.card_sigma]
  refine sum_le_sum fun G _ => ?_
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (Nat.le_succ _) (small_covered n G.d M (G.Header Y M)
    (physical M _ _ _ _))

variable [Fintype Z] (m M : ℕ)
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

theorem direct_members :
    Nat.card (Column m M P V μ hμ weighted) ≤ directWork m M P V μ hμ weighted := by
  rw [Column,Nat.card_sigma]
  refine sum_le_sum fun z _ => ?_
  rw [Nat.card_prod,Nat.card_sigma]
  refine Nat.mul_le_mul (Nat.le_succ _) (le_trans ?_ (Nat.le_succ _))
  refine sum_le_sum fun τ _ => ?_
  rw [PairRows,Nat.card_pi]
  exact prod_le_prod' fun b _ => raw_covered n (offset P V z b τ) M
    (header M P V μ hμ weighted z b τ) (physical M _ _ _ _)

theorem marked_members (Y : Heights n I H) (G : Bool × Bool → Site n H m) :
    Nat.card (Slice M Y G) ≤ marked M Y G := by
  rw [Slice,Nat.card_pi]
  exact prod_le_prod' fun i _ => small_covered n (G i).d M ((G i).Header Y M)
    (physical M _ _ _ _)

theorem pair_members :
    Nat.card (PairColumn m M P V μ hμ) ≤ pairWork m M P V μ hμ := by
  rw [PairColumn,Nat.card_sigma]
  refine sum_le_sum fun z _ => ?_
  rw [Nat.card_prod,Nat.card_sigma]
  refine Nat.mul_le_mul (Nat.le_succ _) (le_trans ?_ (Nat.le_succ _))
  refine sum_le_sum fun τ _ => ?_
  rw [PairSlice,Nat.card_sigma]
  exact (sum_le_sum (fun pat _ => marked_members m M E₁
    (pairSites P V z τ pat))).trans (Nat.le_succ _)


theorem local_members :
    Nat.card (Extra m M P V μ hμ weighted) ≤ localWork m M P V μ hμ weighted := by
  have c := direct_members m M P V μ hμ weighted
  have s := site_members m M E₀
  rw [Extra,Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,localWork]
  omega

theorem coded_members :
    Nat.card (Build.CompressedExtra P V μ hμ m M) ≤ codedWork m M P V μ hμ := by
  have c := pair_members m M P V μ hμ
  have s := small_members m M E₁
  rw [Build.CompressedExtra,Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_sum,
    Nat.card_sum,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,codedWork]
  omega

end
end IntervalSums.Signed.Gram.Candidates
