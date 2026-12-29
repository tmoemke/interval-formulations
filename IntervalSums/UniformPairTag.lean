/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformSelect
public import IntervalSums.PacketSignedServing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A joint address tag independent of the endpoint policy

The original tag retains the raw counts on the exact selection.
The four candidate sites and the central bucket for every possible
selection permit a different pattern to be chosen later.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev PairTag (n H m : ℕ) :=
  Tag n m × (Bool → Bool → Option (Site n H m)) × ((Bool → Option Bool) → Fin (2^m))

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : RankData n V.H) (z : Z)
    (τ : PairTag n V.H m) (pat : Bool → Option Bool) (b : Bool)

local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "turn" => Turns.memory (Full.cap m) j₀

variable (m M) in
def pairTag : PairTag n V.H m :=
  (tag m M P V μ hμ false R z,candidates P V R m z,fun k =>
    ⟨Target.bucket (2^bands P V z m turn k) h₀ (R.r (P.addr z).cut),
      (Target.bucket_lt (Nat.two_pow_pos _) _ _).trans_le
        (Nat.pow_le_pow_right (by decide) ((min_le_left _ _).trans (Nat.sub_le _ _)))⟩)

def centerSite : Site n V.H m :=
  let v := τ.1.2.2.2.2.2
  ⟨levelFin P V z,none,PatternRoles.singleton m,v.1,v.2,v.1,v.2⟩

def pickSite : Site n V.H m :=
  ((pat b).bind (τ.2.1 b)).getD (centerSite P V z τ)

theorem pickSite_of_some {c : Bool} {G : Site n V.H m}
    (hp : pat b = some c) (hg : τ.2.1 b c = some G) :
    pickSite P V z τ pat b = G := by
  simp [pickSite,hp,hg]

theorem center_realized (ht : pairTag m M P V μ hμ R z = τ) :
    (centerSite P V z τ).Realized R := by
  subst τ
  exact Site.between_realized R (levelFin P V z) none (PatternRoles.singleton m)
    (P.addr z).cut (P.addr z).cut ⟨rfl,rfl⟩

theorem pairTag_selection (α : I → ℝ) (s : Site.CoverSeed n m)
    (ht : pairTag m M P V μ hμ R z = τ) :
    codedSelection P V μ hμ α s M R z = fun a =>
      if codedAdmits P V μ hμ α s M z a (τ.2.1 a false) then some false
      else if codedAdmits P V μ hμ α s M z a (τ.2.1 a true) then some true else none := by
  subst τ
  rfl

end
end IntervalSums.TurnRead.Physical.Direct
