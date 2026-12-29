/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPairCore
public import IntervalSums.UniformPairTag
public import IntervalSums.UniformSelectSite

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tagged supplemental columns for changing the source pattern

A column chooses a proposed pattern for each address. The two sides
of that pattern and the two sides of the original selection are read
together at the same seed. Missing entries use the centre singleton.
No probe policy occurs in the column index.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (X : Ω → RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)
    (τ : PairTag n V.H m)

local notation "D₀" => heights P V μ hμ false
local notation "tagAt" => pairTag m M P V μ hμ

theorem pick_realized (pat : Bool → Option Bool) (b : Bool) (R : RankData n V.H)
    (ht : tagAt R z = τ) : (pickSite P V z τ pat b).Realized R := by
  have hc := center_realized P V μ hμ R z τ ht
  subst τ
  cases hp : pat b with
  | none => simpa [pickSite,hp] using hc
  | some c =>
    change (((pat b).bind (candidateSite P V R m z b)).getD
      (centerSite P V z (tagAt R z))).Realized R
    rw [hp]
    change ((candidateSite P V R m z b c).getD (centerSite P V z (tagAt R z))).Realized R
    cases hg : candidateSite P V R m z b c with
    | none => exact hc
    | some G => exact (candidate_spec P V R m z b c hg).realized

def pairSites (pat : Bool → Option Bool) (a : Bool × Bool) :=
  pickSite P V z τ (if a.1 then τ.1.1 else pat) a.2

variable (M) in
abbrev PairSlice := Σ pat, Slice M D₀ (pairSites P V z τ pat)

variable (m M) in
abbrev PairColumn :=
  Σ z : Z, PhysicalSeeds m M × (Σ τ : PairTag n V.H m, PairSlice M P V μ hμ z τ)

variable (m M) in
def pairKey (ω : Ω) := pairTag m M P V μ hμ (X ω) z

local notation "keyAt" => pairKey m M P V μ hμ X z
local notation "slices" => PairSlice M P V μ hμ z τ
local notation "cols" => PairColumn m M P V μ hμ

theorem pairSites_realized (pat : Bool → Option Bool) (a : Bool × Bool)
    (j : {ω // keyAt ω = τ}) :
    (pairSites P V z τ pat a).Realized (X j.val) :=
  pick_realized P V μ hμ z τ _ _ _ j.property

def pairEntries (j : {ω // keyAt ω = τ}) (e : slices) : ℝ :=
  sliceEntries D₀ (fun i => X i.val) seed (pairSites P V z τ e.1)
    (pairSites_realized P V μ hμ X z τ e.1) j e.2

variable (m M) in
def pairRecords (ω : Ω) (e : cols) :=
  tagged (pairKey m M P V μ hμ X e.1)
    (fun t => pairEntries P V μ hμ X e.2.1 e.1 t) ω e.2.2

variable (m M) in
theorem pair_nonneg (ω : Ω) (e : cols) :
    0 ≤ pairRecords m M P V μ hμ X ω e := by
    unfold pairRecords
    apply tagged_nonneg
    intro t i c
    unfold pairEntries
    exact slice_nonneg _ _ _ _ _ _ _

theorem pair_joint [Fintype Ω] (pat : PairTag n V.H m → Bool → Option Bool)
    (q q' : PairTag n V.H m → Bool → Policy)
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i j t, keyAt i = t → keyAt j = t →
      (∀ b, let G := pickSite P V z t (pat t) b
            (G.actual D₀ M X i seed).vector (q t b) () =
            (G.actual D₀ M X j seed).vector (q t b) ()) →
      (∀ b, let G := pickSite P V z t t.1.1 b
            (G.actual D₀ M X i seed).vector (q' t b) () =
            (G.actual D₀ M X j seed).vector (q' t b) ()) → f i = f j) :
    Observable (pairRecords m M P V μ hμ X) f := by
  intro p hp
  apply tagged_observable keyAt (fun t => pairEntries P V μ hμ X seed z t)
    f _ p (fun e => hp ⟨z,seed,e⟩)
  intro t r hr
  let Y := fun j : {ω // keyAt ω = t} => X j.val
  let v := fun a : Bool × Bool => if a.1 then q' t a.2 else q t a.2
  apply slice_observable D₀ Y seed (pairSites P V z t (pat t))
    (pairSites_realized P V μ hμ X z t (pat t)) v _ (fun j => hf j.val) _
    r (fun c => hr ⟨pat t,c⟩)
  exact fun i j h => he i.val j.val t i.property j.property
    (fun b => h (false,b)) (fun b => h (true,b))


theorem pair_observable [Fintype Ω] (pat : PairTag n V.H m → Bool → Option Bool)
    (q : PairTag n V.H m → Bool → Policy)
    (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i j t, keyAt i = t → keyAt j = t →
      (∀ b, let G := pickSite P V z t (pat t) b
            (G.actual D₀ M X i seed).vector (q t b) () =
            (G.actual D₀ M X j seed).vector (q t b) ()) → f i = f j) :
    Observable (pairRecords m M P V μ hμ X) f :=
  pair_joint P V μ hμ X seed z pat q q f hf (fun i j t hi hj h _ => he i j t hi hj h)

end
end IntervalSums.TurnRead.Physical.Direct
