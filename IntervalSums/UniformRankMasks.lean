/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedAddress
public import IntervalSums.PacketExactBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Selection on the physical rank vector

With physical coordinates the endpoint certificate is always present
at a retained incidence. If the shift penalty is small, every adjacent
block is retained. The selection is therefore accurate on both sides.
-/
namespace IntervalSums.TurnRead.Physical.Direct
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (R : RankData n V.H) (z : Z)
local notation "D₀" => heights P V μ hμ false
local notation "h₀" => RankData.level P (Scale.levels P V) z
local notation "j₀" => R.index h₀ (Address.cut (P.addr z))
local notation "sel" => rankSelection P V μ hμ false m M R z

theorem physical_accurate (hn : 0 < n) (hp : (n:ℝ)/(2:ℝ)^m ≤ 2^M)
    (hc : fee P V R z m < 36) (b : Bool) :
    Target.Accurate (sel b) h₀
      (R.r (if b then (P.addr z).cut else (P.query (P.addr z).index).a))
      (R.r (if b then (P.query (P.addr z).index).b else (P.addr z).cut)) := by
  let j := j₀
  let i := R.index h₀ (endpointCut P z b)
  let l := PatternRoles.lookup V.H m h₀ (Turns.memory _ j) b
  have hm : 0 < m := by
    by_contra! h
    have hh := (Shift.le_penalty (by positivity) (Or.inl (rfl : 0 = 0))).trans_lt hc
    rw [show m = 0 by omega] at hh
    norm_num at hh
  have cert (k : Fin (Full.cap m)) (hk : k.val / 2 < m) :=
    cert_physical R D₀ h₀ j k hn rfl (one_le_pow₀ (by norm_num)) le_rfl hp hk
      (endpointCut P z b)
  have he : sel b =
      if i = j then some false else
      if 0 < l.val ∧ l.val / 2 < m ∧ (if b then j+1 = i else i+1 = j)
        then some true else none := by
    unfold rankSelection
    dsimp only
    rw [if_congr (show 0 < m ∧ i = j ∧
        certAt R D₀ h₀ j (endpointCut P z b) (PatternRoles.singleton m) M ↔ i = j from
        ⟨fun h => h.2.1,fun h => ⟨hm,h,cert _ (by simpa [PatternRoles.singleton] using hm)⟩⟩) rfl rfl]
    congr 1
    exact if_congr ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2,cert l h.2.1⟩⟩ rfl rfl
  rw [he]
  split
  · rename_i h
    cases b
    · exact h
    exact h.symm
  rename_i h
  by_cases e : 0 < l.val ∧ l.val / 2 < m ∧ (if b then j+1 = i else i+1 = j)
  · rw [if_pos e]
    cases b <;> exact e.2.2
  rw [if_neg e]
  intro hi'
  have hi : if b then i ≤ j + 1 else j ≤ i + 1 := by cases b <;> exact hi'
  have hne : if b then j+1 = i else i+1 = j := by
    have ho : if b then j ≤ i else i ≤ j := by
      cases b
      · exact Nat.div_le_div_right (R.mono (P.addr z).left)
      · exact Nat.div_le_div_right (R.mono (P.addr z).right)
    split_ifs at hi ho ⊢ <;> omega
  have hh : h₀ ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
  have hx : i / 2^(V.H+1-h₀) = 0 := by
    unfold i
    rw [← R.index_add,Nat.add_sub_of_le hh,R.root_index]
  obtain ⟨hl,hl'⟩ : 0 < l.val ∧ l.val / 2 < m :=
    Shift.kept_neighbor hh hx (R.bound (P.addr z).cut) hne hc
  exact e ⟨hl,hl',hne⟩

end
end IntervalSums.TurnRead.Physical.Direct
