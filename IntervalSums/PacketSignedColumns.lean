/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedTag

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Direct columns for a single address

The two physical tables are multiplied on the same input and shift
before averaging. Only one tag is used on any input. A complete joint
reply determines the slack inside each tag.
-/
namespace IntervalSums.Signed
open Classical Finset
noncomputable section

variable {Ω T : Type} [DecidableEq T] {C : T → Type} (g : Ω → T)
    (M : ∀ t, {ω // g ω = t} → C t → ℝ)

def tagged (ω : Ω) (e : Σ t, C t) :=
  if h : g ω = e.1 then M e.1 ⟨ω,h⟩ e.2 else 0

theorem tagged_nonneg (hn : ∀ t j c, 0 ≤ M t j c) (ω : Ω) (e : Σ t, C t) :
    0 ≤ tagged g M ω e := by
  unfold tagged
  split
  · exact hn ..
  exact le_rfl

theorem tagged_observable [Fintype Ω] [Fintype T] (f : Ω → ℝ)
    (hf : ∀ t, Observable (M t) (fun j => f j.val)) :
    Observable (tagged g M) f := by
  intro p hp
  unfold eval
  rw [← sum_fiberwise univ g]
  refine sum_nonneg fun t _ => ?_
  rw [sum_subtype _ (p := fun ω => g ω = t) (fun j => by simp)]
  apply hf t (fun j => p j.val)
  intro c
  have hh := hp ⟨t,c⟩
  apply hh.trans_eq
  unfold table eval
  let a (ω) := p ω * tagged g M ω ⟨t,c⟩
  refine Eq.trans (b := ∑ ω with g ω = t, a ω) ?_ ?_
  · rw [sum_filter]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : g ω = t
    · exact (if_pos h).symm
    rw [if_neg h]
    simp [tagged,h]
  rw [sum_subtype _ (p := fun ω => g ω = t) (fun j => by simp)]
  exact sum_congr rfl fun j _ => by simp [a,tagged,j.property]

end
end IntervalSums.Signed
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (α : I → ℝ)
    (R : RankData n V.H) (seed : PhysicalSeeds m M) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b

variable (τ : Tag n m) {Ω : Type} (X : Ω → RankData n V.H)

variable (m M) in
def key (ω : Ω) := tag m M P V μ hμ weighted (X ω) z

local notation "keyAt" => key m M P V μ hμ weighted z X
local notation "offsetAt" => offset P V z b τ
local notation "headerAt" => header M P V μ hμ weighted z b τ

def one (ω : Ω) :=
  let Y := X ω
  (D₀).pairOrigin h₀ (Y.block h₀ (Y.index h₀ endpt))
    (Y.block h₀ (Y.index h₀ (P.addr z).cut)) offsetAt seed

def source : Origin M {ω // keyAt ω = τ} offsetAt :=
  Origin.join (H := headerAt) (fun j =>
    (header_eq P V μ hμ weighted (X j.val) seed z b τ j.property ▸
      (one P V μ hμ weighted seed z b τ X j.val).chunk)) (seed offsetAt)

local notation "B" => source P V μ hμ weighted seed z
local notation "rows" => fun a => source P V μ hμ weighted seed z a τ X
local notation "pAt" => strategy M P V μ hμ weighted α z

theorem point_source (j : {ω // keyAt ω = τ}) :
    (B b τ X).point j = one P V μ hμ weighted seed z b τ X j.val := by
  unfold source
  rw [Origin.point_join]
  exact Origin.join_chunk (one P V μ hμ weighted seed z b τ X j.val)
    (header_eq P V μ hμ weighted _ seed z b τ j.property)

theorem read_source (j : {ω // keyAt ω = τ}) :
    outputCount P V μ hμ weighted α (X j.val) seed z b =
      pivotCount ((B b τ X).vector (pAt b τ) j) ((D₀).T h₀ (endpt).val) := by
  rw [output_eq P V μ hμ weighted α _ seed z b τ j.property]
  rw [Origin.vector_eq (ω' := ()) (show (B b τ X).point j =
    (one P V μ hμ weighted seed z b τ X j.val).point () from
      point_source P V μ hμ weighted seed z b τ X j)]
  rfl

variable (M) in
abbrev PairRows :=
  ∀ a, Origin.RawColumns (offset P V z a τ) M (header M P V μ hμ weighted z a τ)

def entries (j : {ω // keyAt ω = τ}) : PairRows M P V μ hμ weighted z τ → ℝ :=
  Origin.rawProduct rows j

theorem entries_nonneg (j : {ω // keyAt ω = τ}) (e : PairRows M P V μ hμ weighted z τ) :
    0 ≤ entries P V μ hμ weighted seed z τ X j e :=
  Origin.rawProduct_nonneg rows j e

theorem entries_observable [Fintype Ω] (w : ℝ) :
    Observable (entries P V μ hμ weighted seed z τ X)
      (fun j => slack P V μ hμ weighted α (X j.val) seed z w) := by
  refine Origin.joint_test rows (fun a => pAt a τ) _
    (fun j => slack_nonneg ..) ?_
  intro i j h
  rw [slack_eq P V μ hμ weighted α _ seed z τ i.property,
    slack_eq P V μ hμ weighted α _ seed z τ j.property]
  apply congrArg
  funext a
  rw [read_source P V μ hμ weighted α seed z a τ X i,
      read_source P V μ hμ weighted α seed z a τ X j,h]

variable (m M) in
abbrev Column :=
  Σ z : Z, PhysicalSeeds m M × (Σ τ : Tag n m, PairRows M P V μ hμ weighted z τ)

variable (m M) in
def records (ω : Ω) (e : Column m M P V μ hμ weighted) :=
  tagged (key m M P V μ hμ weighted e.1 X)
    (fun t => entries P V μ hμ weighted e.2.1 e.1 t X) ω e.2.2

theorem records_nonneg (ω : Ω) (e : Column m M P V μ hμ weighted) :
    0 ≤ records m M P V μ hμ weighted X ω e :=
  tagged_nonneg _ _ (fun t => entries_nonneg _ _ _ _ _ _ _ t X) _ _

theorem observable [Fintype Ω] (w : ℝ) :
    Observable (records m M P V μ hμ weighted X)
      (fun ω => slack P V μ hμ weighted α (X ω) seed z w) := by
  intro p hp
  exact tagged_observable keyAt (fun t => entries P V μ hμ weighted seed z t X)
    _ (fun t => entries_observable P V μ hμ weighted α seed z t X w)
    p (fun e => hp ⟨z,seed,e⟩)

end
end IntervalSums.TurnRead.Physical.Direct
