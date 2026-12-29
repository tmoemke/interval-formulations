/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformPairRecords
public import IntervalSums.UniformScalarCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two coded counts under a varying source selection
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z Ω : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (α : I → ℝ) (s : Site.CoverSeed n m)
    (X : Ω → RankData n V.H) (seed : PhysicalSeeds m M) (z : Z)
    (τ : PairTag n V.H m) (pat : Bool → Option Bool)

local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "tagAt" => pairTag m M P V μ hμ
local notation "sel" => rankSelection P V μ hμ false m M
local notation "picked" => codedSelection P V μ hμ α s M
local notation "ct" => codedCount P V μ hμ α s

def pickPolicy (M : ℕ) (b : Bool) :=
  (pickSite P V z τ pat b).codedPolicy D₀ α s M

def tagPattern (M : ℕ) (a : Bool) : Option Bool :=
  if codedAdmits P V μ hμ α s M z a (τ.2.1 a false) then some false
  else if codedAdmits P V μ hμ α s M z a (τ.2.1 a true) then some true else none

theorem count_at_pick (b : Bool) (R : RankData n V.H) (ht : tagAt R z = τ)
    (hk : pat = picked R z ∨ pat = sel R z) :
    let G := pickSite P V z τ pat b
    ct R seed z pat b = pivotCount
      ((G.actual D₀ M (fun _ : Unit => R) () seed).vector
        (G.codedPolicy D₀ α s M) ()) ((D₀).T h₀ (endpointCut P z b).val) := by
  subst τ
  dsimp only
  cases hb : pat b with
  | none =>
    have he : pickSite P V z (tagAt R z) pat b =
        Site.between R (levelFin P V z) none (PatternRoles.singleton m)
          (P.addr z).cut (P.addr z).cut := by
      rw [pickSite,hb]
      rfl
    rw [he]
    refine codedCount_eq P V μ hμ α s R seed z pat b _
      (Site.between_realized R (levelFin P V z) none (PatternRoles.singleton m)
        (P.addr z).cut (P.addr z).cut ⟨rfl,rfl⟩) rfl ?_ (Site.dst_between ..) ?_ ?_
    · rw [Site.src_between,requested,hb,if_neg (by simp)]
      rfl
    · rw [distance,hb,if_neg (by simp)]
      rfl
    rw [route,hb,if_neg (by simp)]
    rfl
  | some c =>
    have h : ∃ G, candidateSite P V R m z b c = some G := by
      rcases hk with rfl|rfl
      · obtain ⟨G,hG,_⟩ := coded_selected P V μ hμ α s M R z b c hb
        exact ⟨G,hG⟩
      exact ⟨_,selected_candidate P V μ hμ M R z b c hb⟩
    obtain ⟨G,hG⟩ := h
    rw [pickSite_of_some P V z _ _ b hb hG]
    exact codedCount_candidate P V μ hμ α s R seed z pat b hb hG

theorem picked_counts (i j : Ω) (hi : tagAt (X i) z = τ) (hj : tagAt (X j) z = τ)
    (hi' : pat = picked (X i) z ∨ pat = sel (X i) z)
    (hj' : pat = picked (X j) z ∨ pat = sel (X j) z)
    (h : ∀ b, let G := pickSite P V z τ pat b
              (G.actual D₀ M X i seed).vector (G.codedPolicy D₀ α s M) () =
              (G.actual D₀ M X j seed).vector (G.codedPolicy D₀ α s M) ()) :
    ct (X i) seed z pat = ct (X j) seed z pat := by
  funext b
  rw [count_at_pick P V μ hμ α s seed z τ pat b _ hi hi',
      count_at_pick P V μ hμ α s seed z τ pat b _ hj hj']
  exact congrArg (fun v => pivotCount v ((D₀).T h₀ (endpointCut P z b).val)) (h b)

theorem counts_observable [Fintype Ω] (f : Ω → ℝ) (hf : ∀ i, 0 ≤ f i)
    (he : ∀ i j, tagAt (X i) z = tagAt (X j) z →
      ct (X i) seed z (picked (X i) z) = ct (X j) seed z (picked (X j) z) →
      ct (X i) seed z (sel (X i) z) = ct (X j) seed z (sel (X j) z) → f i = f j) :
    Observable (pairRecords m M P V μ hμ X) f := by
  let k := fun t => tagPattern P V μ hμ α s z t M
  apply pair_joint P V μ hμ X seed z k
    (fun t => pickPolicy P V μ hμ α s z t (k t) M)
    (fun t => pickPolicy P V μ hμ α s z t t.1.1 M) f hf
  intro i j t hi hj h h'
  apply he i j (hi.trans hj.symm)
  · have hi' : picked (X i) z = k t := pairTag_selection P V μ hμ _ z t α s hi
    have hj' : picked (X j) z = k t := pairTag_selection P V μ hμ _ z t α s hj
    rw [hi',hj']
    exact picked_counts P V μ hμ α s X seed z t (k t) i j hi hj
      (Or.inl hi'.symm) (Or.inl hj'.symm) h
  have hi' : sel (X i) z = t.1.1 := congrArg (fun u : PairTag n V.H m => u.1.1) hi
  have hj' : sel (X j) z = t.1.1 := congrArg (fun u : PairTag n V.H m => u.1.1) hj
  rw [hi',hj']
  exact picked_counts P V μ hμ α s X seed z t t.1.1 i j hi hj
    (Or.inr hi'.symm) (Or.inr hj'.symm) h'

end
end IntervalSums.TurnRead.Physical.Direct
