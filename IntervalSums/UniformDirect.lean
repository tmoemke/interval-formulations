/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformRaw
public import IntervalSums.PacketSupplement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite alphabet for all nonzero supplemental observations

The restoring map uses the source height and its cut coordinates.
It does not use a word, shift, or objective.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m M : ℕ} {S A I Z Ω : Type} [Fintype I]

private theorem pair_cuts (Y : Heights n I H) (h : ℕ) (R : RankData n H)
    (i j : ℕ) (d : Fin (Full.cap m)) (s : PhysicalSeeds m M) (u : ℕ) :
    ∃ t : Fin (n+2), Y.T h t.val =
      (Y.pairOrigin h (R.block h i) (R.block h j) d s).z () u := by
  let B := R.block h i
  have hh : B.hi ≤ n := R.block_hi h i
  have ht := (B.mark_bounds (2^(m-d.val/2)) (u+1)).2
  exact ⟨⟨B.mark (2^(m-d.val/2)) (u+1),by omega⟩,rfl⟩

abbrev SmallSites (m M : ℕ) (Y : Heights n I H) :=
  Σ G : Site n H m, G.Stage M × Origin.SmallRaw n G.d M (G.Header Y M)

def restoreSite (Y : Heights n I H) (u : SmallSites m M Y) : SiteColumns m M Y :=
  ⟨u.1,u.2.1,Origin.restoreRaw (Y.T u.1.h.val) u.2.2⟩


theorem site_support (Y : Heights n I H) (X : Ω → RankData n H) (ω : Ω)
    (e : SiteColumns m M Y) (he : siteRecords m M Y X ω e ≠ 0) :
    ∃ c : SmallSites m M Y, restoreSite Y c = e := by
  rcases e with ⟨G,u,e⟩
  change G.row Y M X ω u e ≠ 0 at he
  unfold Site.row at he
  split at he
  · rename_i h
    let s : PhysicalSeeds m M := Function.update (Classical.choice inferInstance) G.d u
    let A := Origin.join (G.data Y M X) u
    let j : G.Support X := ⟨ω,h⟩
    have hh : A.point j = G.actual Y M X ω s := by
      have hh := G.point Y M X j s
      simpa only [s,Function.update_self] using hh
    have hp : A.z j = (G.actual Y M X ω s).z () :=
      congrArg (fun B : Origin M Unit G.d => B.z ()) hh
    have ht (i : ℕ) : ∃ t : Fin (n+2), Y.T G.h.val t.val = A.z j i := by
      rw [hp]
      exact pair_cuts Y G.h.val (X ω) (G.src (X ω)) (G.dst (X ω)) G.d s i
    obtain ⟨v,hv⟩ := Origin.restore_raw_nonzero A j _ ht e he
    exact ⟨⟨G,u,v⟩,by unfold restoreSite; dsimp only; rw [hv]⟩
  exact (he rfl).elim


variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (z : Z)
    (τ : Tag n m) (X : Ω → RankData n V.H)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "fct" => Heights.T (heights P V μ hμ weighted)
local notation "param" => header M P V μ hμ weighted z

variable (M) in
abbrev SmallPair :=
  ∀ a, Origin.SmallRaw n (offset P V z a τ) M (param a τ)

def restorePair (e : SmallPair M P V μ hμ weighted z τ) :
    PairRows M P V μ hμ weighted z τ :=
  fun a => Origin.restoreRaw (fct h₀) (e a)

variable (m M) in
abbrev SmallColumn :=
  Σ z : Z, PhysicalSeeds m M × (Σ τ : Tag n m, SmallPair M P V μ hμ weighted z τ)

def restoreColumn (e : SmallColumn m M P V μ hμ weighted) :
    Column m M P V μ hμ weighted :=
  ⟨e.1,e.2.1,e.2.2.1,restorePair P V μ hμ weighted e.1 e.2.2.1 e.2.2.2⟩


private theorem point_z {d : Fin (Full.cap m)} {Ω : Type}
    {A : Origin M Ω d} {j : Ω} {B : Origin M Unit d} (h : A.point j = B) :
    A.z j = B.z () := congrArg (fun u : Origin M Unit d => u.z ()) h

set_option maxHeartbeats 600000 in
theorem pair_support (s : PhysicalSeeds m M) (j : {ω // key m M P V μ hμ weighted z X ω = τ})
    (e : PairRows M P V μ hμ weighted z τ)
    (he : entries P V μ hμ weighted s z τ X j e ≠ 0) :
    ∃ c : SmallPair M P V μ hμ weighted z τ, restorePair P V μ hμ weighted z τ c = e := by
  let row := fun a => source P V μ hμ weighted s z a τ X
  have hs (a : Bool) : (row a).rawRecord j (e a) ≠ 0 := by
    intro h
    apply he
    exact prod_eq_zero (f := fun b => (row b).rawRecord j (e b)) (mem_univ a) h
  have ht (a : Bool) (i : ℕ) : ∃ t : Fin (n+2), fct h₀ t.val = (row a).z j i := by
    have hh := point_source P V μ hμ weighted s z a τ X j
    have hp : (row a).z j = (one P V μ hμ weighted s z a τ X j.val).z () :=
      point_z (A := row a) (j := j) (B := one P V μ hμ weighted s z a τ X j.val) hh
    rw [hp]
    exact pair_cuts D₀ h₀ (X j.val) ((X j.val).index h₀ (endpointCut P z a))
      ((X j.val).index h₀ (P.addr z).cut) (offset P V z a τ) s i
  choose v hv using fun a => Origin.restore_raw_nonzero (row a) j _ (ht a) (e a) (hs a)
  exact ⟨v,funext hv⟩

theorem column_support (ω : Ω) (e : Column m M P V μ hμ weighted)
    (he : records m M P V μ hμ weighted X ω e ≠ 0) :
    ∃ c : SmallColumn m M P V μ hμ weighted, restoreColumn P V μ hμ weighted c = e := by
  rcases e with ⟨z,s,τ,e⟩
  unfold records tagged at he
  dsimp only at he
  split at he
  · rename_i h
    obtain ⟨v,hv⟩ := pair_support P V μ hμ weighted z τ X s ⟨ω,h⟩ e he
    exact ⟨⟨z,s,τ,v⟩,by unfold restoreColumn; dsimp only; rw [hv]⟩
  exact (he rfl).elim

variable (m M) in
abbrev SmallExtra :=
  SmallColumn m M P V μ hμ weighted ⊕ SmallSites m M D₀ ⊕ ((I × Bool) ⊕ Z)

variable (m M) in
def restore : SmallExtra m M P V μ hμ weighted → Extra m M P V μ hμ weighted
  | .inl e => .inl (restoreColumn P V μ hμ weighted e)
  | .inr (.inl e) => .inr (.inl (restoreSite D₀ e))
  | .inr (.inr e) => .inr (.inr e)


private theorem supported {K G : Type} [Fintype K] {w : Ω → K → ℝ} {M : Ω × K → G → ℝ}
    {x : Ω} {e : G} (h : averaged w M x e ≠ 0) : ∃ k, M (x,k) e ≠ 0 := by
  by_contra! hzero
  apply h
  exact sum_eq_zero fun k _ => mul_eq_zero_of_right _ (hzero k)

variable (m M) in
theorem restore_nonzero (x : AcceptedWord P) (e : Extra m M P V μ hμ weighted)
    (h : supplement m M P V μ hμ weighted x e ≠ 0) :
    ∃ c, restore m M P V μ hμ weighted c = e := by
  rcases e with e|e|e
  · unfold supplement at h
    obtain ⟨k,hk⟩ := supported h
    obtain ⟨c,hc⟩ := column_support P V μ hμ weighted (shifted P V) (x,k) e hk
    exact ⟨.inl c,congrArg Sum.inl hc⟩
  · unfold supplement at h
    obtain ⟨k,hk⟩ := supported h
    obtain ⟨c,hc⟩ := site_support D₀ (shifted P V) (x,k) e hk
    exact ⟨.inr (.inl c),congrArg Sum.inr (congrArg Sum.inl hc)⟩
  exact ⟨.inr (.inr e),rfl⟩

end
end IntervalSums.TurnRead.Physical.Direct
