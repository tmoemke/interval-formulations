/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactEnabled
public import IntervalSums.PacketExactCharge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two selection tests on a sampled target

A selected singleton and a selected neighbor each imply the exact
sampled displacement. Conversely the appropriate displacement, a
retained distance, and certification by the absolute endpoint cells
force the indicated selection, independently of the address weight.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : Bool} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

open RankData

def endpointCut (P : Instance n A S I Z) (z : Z) (b : Bool) :=
  if b then (P.query (P.addr z).index).b else (P.query (P.addr z).index).a

def certAt {D : ℕ} (R : RankData n D) (d : Heights n I D)
    (h j : ℕ) (u : Fin (n+1)) (l : Fin (Full.cap m)) (M : ℕ) :=
  Cuts.certifies (d.T h)
    (some (Cuts.absoluteCells R h (R.index h u) j (d.T h) l M)) u.val




namespace VerifierTree
variable (H : VerifierTree weight hk probe T)
    {t : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
local notation "pkg" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "coords" => heights P V μ hμ weighted
local notation "tab" => table P V hε hε' μ hμ weighted hn (Packet.tuple (pkg)) (Packet.context (pkg))
local notation "dist" => distances P V m (Packet.tuple (pkg))



local notation "u" => Packet.height (pkg)

omit [Fintype Z] in
theorem selection_test (z : Z) (hz : (pkg).targets z) (b : Bool) :
    (pkg).selection z b =
      if 0 < m ∧ Cuts.certifies ((coords).T u) ((tab) 0 b false) (endpointCut P z b).val
      then some false
      else if 0 < ((dist) u b).val ∧ ((dist) u b).val / 2 < m ∧
        Cuts.certifies ((coords).T u) ((tab) 0 b true) (endpointCut P z b).val
      then some true else none := by
  change Cuts.decideSide coords u dist tab (RankData.level P (Scale.levels P V) z) b
    ((coords).anchor ((P.addr z).index,b)) = _
  have he : (coords).anchor ((P.addr z).index,b) = (endpointCut P z b).val := by cases b <;> rfl
  rw [he,hz.2.1,Cuts.decideSide,show Cuts.offset m u (level P V (pkg).tuple) = 0 by
    apply Fin.ext; simp [Cuts.offset,Packet.height]]

include H

theorem actual_index (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) :
    H.ranks.index u (P.addr z).cut = H.blockIndex t := by
  obtain ⟨hl,_,ha,hb⟩ := hz
  obtain ⟨h₁,h₂⟩ := H.block_bounds t ht hl
  exact (H.ranks.mem_block (H.ranks.index_mem _ _) _).mp
    ⟨h₁.le.trans ha,hb.trans (Nat.succ.inj h₂).ge⟩

theorem self_iff (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) (b : Bool) :
    (pkg).selection z b = some false ↔
      0 < m ∧ H.ranks.index u (endpointCut P z b) = H.blockIndex t ∧
        certAt H.ranks coords u (H.blockIndex t) (endpointCut P z b) (PatternRoles.singleton m) M := by
  rw [selection_test z hz b,H.own_offer ht hz.1 b]
  constructor
  · intro he
    split at he
    · rename_i h
      have hi := Cuts.certified_inside coords _ _ _ _ _ _ h.2
      have hj := (H.ranks.mem_block (H.ranks.index_mem _ _) (endpointCut P z b)).mp hi
      refine ⟨h.1,hj,?_⟩
      rw [certAt,hj]
      exact h.2
    · split at he <;> contradiction
  · rintro ⟨hm,hj,hc⟩
    rw [certAt,hj] at hc
    exact if_pos ⟨hm,hc⟩

theorem neighbor_iff (ht : 0 < T.count t) {z : Z} (hz : (pkg).targets z) (b : Bool) :
    (pkg).selection z b = some true ↔
      0 < ((dist) u b).val ∧ ((dist) u b).val / 2 < m ∧
        (if b then H.blockIndex t + 1 = H.ranks.index u (endpointCut P z b)
         else H.ranks.index u (endpointCut P z b) + 1 = H.blockIndex t) ∧
        certAt H.ranks coords u (H.blockIndex t) (endpointCut P z b) ((dist) u b) M := by
  constructor
  · intro hs
    rw [selection_test z hz b] at hs
    split at hs
    · contradiction
    split at hs
    · rename_i h
      obtain ⟨hp,hm,hc⟩ := h
      have hen := H.offer_enabled ht hz.1 b hp (by
        obtain ⟨_,he,_⟩ := hc
        rw [he]; exact Option.some_ne_none _)
      obtain ⟨v,_,hh,hne,_⟩ := H.crossing t ht _ b hen
      have he := H.near_offer ht b hen
      have hi : (if b then H.blockIndex t + 1 else H.blockIndex t - 1) = H.blockIndex v := by
        split_ifs at hne ⊢ <;> omega
      rw [he,hi] at hc
      have hj := Cuts.certified_inside coords _ _ _ _ _ _ hc
      have hv : H.blockIndex v ∈ H.ranks.occupied u := by
        rw [← hh]
        exact H.ranks.index_mem _ _
      have hx := (H.ranks.mem_block hv (endpointCut P z b)).mp hj
      rw [certAt,hx]
      exact ⟨hp,hm,hne,hc⟩
    contradiction
  · rintro ⟨hp,hm,hi,hc⟩
    have hen := H.near_enabled ht hz.1 b hp _ (H.ranks.index_mem _ _) hi
    have he := H.near_offer ht b hen
    have hj : (if b then H.blockIndex t + 1 else H.blockIndex t - 1) =
        H.ranks.index u (endpointCut P z b) := by split_ifs at hi ⊢ <;> omega
    rw [hj] at he
    have hne : (pkg).selection z b ≠ some false := by
      intro h
      have hx := ((H.self_iff ht hz b).mp h).2.1
      split_ifs at hi <;> omega
    rw [selection_test z hz b] at hne ⊢
    rw [he]
    split
    · rename_i h
      exact (hne (if_pos h)).elim
    exact if_pos ⟨hp,hm,hc⟩

end VerifierTree

end
end IntervalSums.TurnRead.Physical
