/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The unique physical site serving a selected anchor

For two fixed source and target intervals the test for an address
uses only the query height, orientation, certificate and cut positions.
Selection is equivalent to membership at the indicated realized site.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Finset Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Signed
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I]


namespace Site

variable (R : RankData n H) (h : Fin (H+1)) (dir : Option Bool)
    (d : Fin (Full.cap m)) (u v : Fin (n+1))

def lower (t : Fin (n+1)) : Fin (n+1) :=
  ⟨(R.block h.val (R.index h.val t)).lo,Nat.lt_succ_of_le
    ((R.block _ _).nonempty.trans (R.block_hi _ _))⟩

def upper (t : Fin (n+1)) : Fin (n+1) :=
  ⟨(R.block h.val (R.index h.val t)).hi,Nat.lt_succ_of_le (R.block_hi _ _)⟩

def between : Site n H m :=
  ⟨h,dir,d,lower R h u,upper R h u,lower R h v,upper R h v⟩

theorem lower_index : R.index h.val (lower R h u) = R.index h.val u :=
  (R.mem_block (R.index_mem _ _) _).mp ⟨le_rfl,(R.block _ _).nonempty⟩

theorem src_between :
    (between R h dir d u v).src R = R.index h.val u :=
  lower_index R h u

theorem dst_between :
    (between R h dir d u v).dst R = R.index h.val v :=
  lower_index R h v

def Cross (m H h i j : ℕ) (d : Fin (Full.cap m)) (dir : Option Bool) :=
  match dir with
  | none => d = PatternRoles.singleton m ∧ i = j
  | some b =>
      0 < d.val ∧ d.val/2 < m ∧
      (if b then j+1 = i else i+1 = j) ∧
      d = PatternRoles.lookup H m h (Turns.memory _ j) b

variable (G : Site n H m) (D : Heights n I H) (M : ℕ)

def Serves (b : Bool) :=
  0 < m ∧ G.h = h ∧ (G.dir = none ∨ G.dir = some b) ∧
  (G.lo.val ≤ u.val ∧ u.val ≤ G.hi.val) ∧
  (G.left.val ≤ v.val ∧ v.val ≤ G.right.val) ∧
  Cuts.certifies (D.T h.val) (some (G.cells D M)) u.val

theorem between_realized (hc : Cross m H h.val (R.index h.val u) (R.index h.val v) d dir) :
    (between R h dir d u v).Realized R := by
  dsimp only [Realized]
  rw [src_between,dst_between]
  exact ⟨rfl,rfl,rfl,rfl,hc⟩

theorem between_serves {b : Bool} (hm : 0 < m) (hd : dir = none ∨ dir = some b)
    (hc : Cross m H h.val (R.index h.val u) (R.index h.val v) d dir)
    (ht : certAt R D h.val (R.index h.val v) u d M) :
    Serves h u v (between R h dir d u v) D M b := by
  refine ⟨hm,rfl,hd,(R.mem_block (R.index_mem _ _) _).mpr rfl,
    (R.mem_block (R.index_mem _ _) _).mpr rfl,?_⟩
  rw [cells_eq _ R D M (between_realized _ _ _ _ _ _ hc),src_between,dst_between]
  exact ht

theorem serving_unique {b : Bool} (hr : G.Realized R) (hs : G.Serves h u v D M b) :
    G = between R h G.dir G.d u v ∧
      Cross m H h.val (R.index h.val u) (R.index h.val v) G.d G.dir ∧
      certAt R D h.val (R.index h.val v) u G.d M := by
  obtain ⟨_,rfl,_,hu,hv,ht⟩ := hs
  rw [G.cells_eq R D M hr] at ht
  obtain ⟨hl,hh,hl',hh',hc⟩ := hr
  have hi : R.index G.h.val u = G.src R := by
    apply (R.mem_block (R.index_mem _ _) _).mp
    rwa [← hl,← hh] at hu
  have hj : R.index G.h.val v = G.dst R := by
    apply (R.mem_block (R.index_mem _ _) _).mp
    rwa [← hl',← hh'] at hv
  refine ⟨?_,?_,?_⟩
  · apply Site.ext <;> try rfl
    all_goals
      apply Fin.ext
      dsimp only [between,lower,upper]
      first | rw [hi,hl] | rw [hi,hh] | rw [hj,hl'] | rw [hj,hh']
  · rw [hi,hj]
    exact hc
  unfold certAt
  rw [hi,hj]
  exact ht

end Site

variable (P : Instance n A S I Z) {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (M : ℕ)
    (G : Site n V.H m) (R : RankData n V.H) (z : Z) (b : Bool)

local notation "D₀" => heights P V μ hμ weighted
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "i₀" => R.index h₀ (endpointCut P z b)
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ weighted m M R z
local notation "endpt" => endpointCut P z b
local notation "dist" => distance P V z m (Turns.memory _ j₀) sel b


def levelFin : Fin (V.H+1) :=
  ⟨h₀,Nat.lt_succ_of_le ((Scale.levels P V).height_le _)⟩

def selectedSite : Site n V.H m :=
  Site.between R (levelFin P V z) (route sel b) dist endpt (P.addr z).cut

def delivered :=
  G.Serves (levelFin P V z) endpt (P.addr z).cut D₀ M b

theorem serving_selected (hr : G.Realized R) (hs : delivered P V μ hμ weighted M G z b) :
    sel b ≠ none ∧ G = selectedSite P V μ hμ weighted M R z b := by
  obtain ⟨he,hc,ht⟩ := G.serving_unique R (levelFin P V z) endpt (P.addr z).cut D₀ M hr hs
  have hh : Site.Cross m V.H h₀ i₀ j₀ G.d G.dir := hc
  change certAt R D₀ h₀ j₀ endpt G.d M at ht
  rcases hs.2.2.1 with hd|hd
  · rw [hd] at hh
    obtain ⟨hd',hi⟩ := hh
    rw [hd'] at ht
    have hu : sel b = some false :=
      if_pos ⟨hs.1,hi,ht⟩
    rw [selectedSite]
    unfold route distance
    rw [hu]
    simp only [Option.some.injEq,Bool.false_eq_true,if_false]
    exact ⟨by simp,he.trans (by rw [hd,hd'])⟩
  rw [hd] at hh
  obtain ⟨hl,hm,hi,hd'⟩ := hh
  rw [hd'] at ht hl hm
  have hu : sel b = some true := by
    unfold rankSelection
    dsimp only
    rw [if_neg (fun h => by have he := h.2.1; split at hi <;> omega)]
    exact if_pos ⟨hl,hm,hi,ht⟩
  rw [selectedSite]
  unfold route distance
  rw [hu]
  simp only [if_true]
  exact ⟨by simp,he.trans (by rw [hd,hd'])⟩

theorem selected_serving (ha : sel b ≠ none) :
    let G := selectedSite P V μ hμ weighted M R z b (m := m)
    G.Realized R ∧ delivered P V μ hμ weighted M G z b := by
  intro G
  have hh (hd : route sel b = none ∨ route sel b = some b)
      (hm : 0 < m) (hc : Site.Cross m V.H h₀ i₀ j₀ dist (route sel b))
      (ht : certAt R D₀ h₀ j₀ endpt dist M) :
      G.Realized R ∧ delivered P V μ hμ weighted M G z b :=
    ⟨Site.between_realized R (levelFin P V z) _ _ _ _ hc,
      Site.between_serves R (levelFin P V z) _ _ _ _ D₀ M hm hd hc ht⟩
  have hs : sel b = sel b := rfl
  conv_rhs at hs => unfold rankSelection; dsimp only
  split at hs
  · rename_i h
    refine hh ?_ h.1 ?_ ?_ <;> simp only [route,distance] <;> rw [hs]
    · exact Or.inl rfl
    · exact ⟨rfl,h.2.1⟩
    exact h.2.2
  let l := PatternRoles.lookup V.H m h₀ (Turns.memory _ j₀) b
  by_cases h : 0 < l.val ∧ l.val / 2 < m ∧
      (if b then j₀+1 = i₀ else i₀+1 = j₀) ∧ certAt R D₀ h₀ j₀ endpt l M
  · rw [if_pos h] at hs
    refine hh ?_ (Nat.zero_le _ |>.trans_lt h.2.1) ?_ ?_ <;> simp only [route,distance] <;> rw [hs]
    · exact Or.inr rfl
    · exact ⟨h.1,h.2.1,h.2.2.1,rfl⟩
    exact h.2.2.2
  rw [if_neg h] at hs
  exact False.elim (ha hs)

end
end IntervalSums.TurnRead.Physical.Direct
