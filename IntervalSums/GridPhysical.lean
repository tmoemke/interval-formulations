/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CertifiedRouting
public import IntervalSums.PathReading

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing physical entries independently of their encoding

The data seen at a particular word and shift only depend on the
two blocks, height, distance and seed. Local references can differ.
A padded argument of a one-sided computation uses the singleton.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type} [Fintype I]

theorem same_origin (d : Heights n I H) (seed : PhysicalSeeds m P)
    {t t' h h' : ℕ} {k k' : Fin (Full.cap m)} (B : Touching n k t) (B' : Touching n k' t')
    (hk : k = k') (hh : h = h') (hs : B.source = B'.source) (ht : B.target = B'.target) :
    HEq (B.origin (d.T h) (d.separated h) (d.start h).ge seed)
      (B'.origin (d.T h') (d.separated h') (d.start h').ge seed) := by
  subst k' h'
  apply heq_of_eq
  exact Touching.origin_eq _ _ _ _ _ _ hs (by rw [Touching.span,hs,ht]; rfl)

variable (node : Ω → Option (Realized n H m u C))
    (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (k : Distance m) (j : Role m) (a : Bool)

include hr hw in
theorem all_offers :
    offers (placement node d hn) w u k j.1 a (j.2.1.val a == some true) =
      cells (placement node d hn) w (distance k u j a) j a := by
  cases h : j.2.1.val a with
  | none =>
    rw [offers,cells_eq node d hn r hr w hw,cells_eq node d hn r hr w hw]
    simp [candidate,indicates,distance,h]
  | some b =>
    cases b <;> exact offer_grid node d hn r hr w hw k j a _ h

include hr hw in
theorem grid_search (α : I → ℝ) (i : ℕ) (hi : i ∈ r.X.occupied (u+j.1.val))
    (he : indicates j.2.1 a i (r.x/2^j.1.val)) :
    let b := gridBlock r.cuts r.occ (distance k u j a) j.1 i hi (near he) a
    searchAt d u (offers (placement node d hn) w u k) α j a =
      d.policy (u+j.1.val) α (if j.2.1.val a = some true then some a else none)
        (some (blockCells d.weighted (u+j.1.val) b.source b.target (d.T (u+j.1.val)) (distance k u j a) P)) := by
  intro b
  have hex : ∃ i, i ∈ r.X.occupied (u+j.1.val) ∧ indicates j.2.1 a i (r.x/2^j.1.val) := ⟨i,hi,he⟩
  have heq : hex.choose = i := unique _ _ hex.choose_spec.2 he
  simp only [searchAt,all_offers node d hn r hr w hw k j a,cells_eq node d hn r hr w hw,
    dif_pos hex,beq_iff_eq,heq]
  rfl

end
end IntervalSums.RankData.Cuts
