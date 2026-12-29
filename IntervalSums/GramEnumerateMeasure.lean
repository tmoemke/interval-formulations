/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateFactors

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Proposal counts before testing all address and incidence records

The extra unit at each factor includes its empty prefix. In particular
the four-way product bounds the sum of its individual one-site runs,
the partial products and the joint proposals.
-/
namespace IntervalSums.Signed.Gram.Candidates
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M N u H : ℕ} {Q : ℝ} {S A I Z : Type} [Fintype I]

def atSite (small : Bool) (M : ℕ) (Y : Heights n I H) (G : Site n H m) :=
  candidates small n M G.d (G.Header Y M) + 1

def siteWork (small : Bool) (m M : ℕ) (Y : Heights n I H) :=
  ∑ G : Site n H m, (Nat.card (G.Stage M) + 1) * atSite small M Y G

def marked (M : ℕ) (Y : Heights n I H) (G : Bool × Bool → Site n H m) :=
  ∏ i, atSite true M Y (G i)

variable [Fintype Z] (m M : ℕ)
    (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

def directWork :=
  ∑ z : Z, (Nat.card (PhysicalSeeds m M)+1) *
    ((∑ τ : Tag n m, ∏ b : Bool, (candidates false n M (offset P V z b τ)
      (header M P V μ hμ weighted z b τ) + 1)) + 1)

def pairWork :=
  ∑ z : Z, (Nat.card (PhysicalSeeds m M)+1) *
    ((∑ τ : PairTag n V.H m, ((∑ pat : Bool → Option Bool,
      marked M E₁ (pairSites P V z τ pat)) + 1)) + 1)

def localWork :=
  directWork m M P V μ hμ weighted + siteWork false m M E₀ +
    (Nat.card I * 2 + Nat.card Z) + 1

def codedWork :=
  pairWork m M P V μ hμ + siteWork true m M E₁ +
    (Nat.card (Site n V.H m) + Nat.card I * 2) + (Nat.card I * 2 + Nat.card Z) + 1

end
end IntervalSums.Signed.Gram.Candidates

namespace IntervalSums.Signed.Gram.Candidates.Room
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
  TurnRead.Physical TurnRead.Physical.Direct Enumerate

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n m M N u H : ℕ} {Q : ℝ} {S A I Z : Type} [Fintype I] {small : Bool}

private theorem span_le (X : Heights n I H) (hn : 0 < n) (h : ℕ)
    (u v : Fin (n+1)) :
    X.T h (v.val+1) - X.T h u.val ≤ 5 * n := by
  have hm := (X.separated h).strict.monotone
  have h₀ := hm (Nat.zero_le u.val)
  rw [X.start] at h₀
  exact (sub_le_self _ h₀).trans ((hm v.isLt).trans (X.stop h hn))

variable (R : Room n m M N Q u small) (hn : 0 < n) (hN : n ≤ N)
include R hn hN

theorem atSite_bound (Y : Heights n I H) (G : Site n H m) :
    Within (2^u) (atSite small M Y G) 29 :=
  R.record hN G.d (G.Header Y M) rfl (ShortHeader.exponent_bound (max_le
    (span_le Y hn _ _ _) (span_le Y hn _ _ _)))

theorem siteWork_bound (Y : Heights n I H) (hH : H+2 ≤ (2^u)^5) :
    Within (2^u) (siteWork small m M Y) 47 := by
  apply sum_bound (R.sites hN hH) (l := 32)
  intro G
  let f : G.Stage M → PhysicalSeeds m M := fun y =>
    Function.update (Classical.choice inferInstance : PhysicalSeeds m M) G.d y
  have hf : Function.Injective f := by
    intro x y he
    simpa only [f, Function.update_self] using congrFun he G.d
  exact (Within.add R.two (Within.one
    ((Nat.card_le_card_of_injective f hf).trans R.seed)) R.one).mul (R.atSite_bound hn hN Y G)

omit R
variable [Fintype Z] (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (hz : Fintype.card Z ≤ N)
include hz

local notation "E₀" => heights P V μ hμ weighted
local notation "E₁" => heights P V μ hμ false

theorem directWork_bound (R : Room n m M N Q u false) :
    Within (2^u) (directWork m M P V μ hμ weighted) 81 := by
  apply sum_bound (R.items hz) (l := 80)
  intro z
  apply Within.mul (Within.add R.two (Within.one R.seed) R.one) (j := 77)
  apply Within.add R.two _ R.one (i := 75)
  apply sum_bound (R.tags hN) (l := 58)
  intro τ
  apply prod_bound Fintype.card_bool (l := 29)
  intro b
  exact R.record hN _ _ rfl (ShortHeader.exponent_bound (max_le
    (span_le E₀ hn _ _ _) (span_le E₀ hn _ _ _)))

theorem pairWork_bound (R : Room n m M N Q u true) (hH : V.H+2 ≤ (2^u)^5) :
    Within (2^u) (pairWork m M P V μ hμ) 222 := by
  apply sum_bound (R.items hz) (l := 221)
  intro z
  apply Within.mul (Within.add R.two (Within.one R.seed) R.one) (j := 218)
  apply Within.add R.two _ R.one (i := 216)
  apply sum_bound (R.pairTags hN hH) (l := 122)
  intro τ
  apply Within.add R.two _ R.one (i := 120)
  have hp : Within (2^u) (Nat.card (Bool → Option Bool)) 4 := by rw [patterns]; exact R.nine
  apply sum_bound hp (l := 116)
  intro pat
  apply prod_bound (show Fintype.card (Bool × Bool) = 4 by simp) (l := 29)
  intro i
  exact R.atSite_bound hn hN E₁ _

end IntervalSums.Signed.Gram.Candidates.Room
