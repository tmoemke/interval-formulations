/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformResources
public import IntervalSums.UniformRaw
public import IntervalSums.PacketSignedSizeRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cardinality of a raw source recorded by physical cuts
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision Anchor.Subdivision.Witness Comparison.Pivot.Band
  Labels.Multi TurnRead.Physical.Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M N n u : ℕ} {Q : ℝ} (R : Resources n m M N Q u)
    (d : Fin (IntervalSums.Full.cap m)) (H : PhysicalHeader)

private theorem transcript_eq :
    Transcript d M H = Option ((topRow d).PhysicalRow M d.val H) := by
  have he : (topRow d).excess = 0 := by
    change (m-d.val/2) - Nat.log 2 (2^(m-d.val/2)) = 0
    rw [Nat.log_pow (by decide : 1 < 2),Nat.sub_self]
  unfold Allocation.PhysicalRow Cells.Naming.Row
  rw [he]
  rfl


include R

theorem transcript_count : Nat.card (Transcript d M H) ≤ 2^(2*u) := by
  let F := family m
  let G := allHeaders m H
  let Y : ∀ i, Row F G M i := fun i =>
    emptyRow (RawRole.allocation F i.2) (RawRole.header G i.2) M i.1
  let save : (topRow d).PhysicalRow M d.val H → F.PhysicalRows M G :=
    fun p => rowsOf F G (Function.update Y (top d) p)
  have hs : Function.Injective save := by
    intro x y he
    have hh := congrFun (rowsOf_inj F G he) (top d)
    simpa only [Function.update_self] using hh
  letI : Finite (F.PhysicalRows M G) := F.physical_finite _ _
  have hx := (Nat.card_le_card_of_injective save hs).trans (R.rows F G)
  have hp := R.pos
  have he : 2^u + 1 ≤ 2^(2*u) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : u+1 ≤ 2*u))
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := u)
    omega
  letI := Fintype.ofFinite (F.PhysicalRows M G)
  letI : Finite ((topRow d).PhysicalRow M d.val H) :=
    ((topRow d).physical_bound M d.val H).1
  letI := Fintype.ofFinite ((topRow d).PhysicalRow M d.val H)
  rw [transcript_eq,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card]
  exact (Nat.add_le_add_right hx _).trans he


theorem letter_count (hf : H.f < Packets.digits n) :
    Nat.card (Letters d M H) ≤ 2^(5*u) := by
  apply (Nat.card_le_card_of_injective _ (NamedKey.encode_injective (d := D M d.val)
    (tree_bound m d.val) hf)).trans
  rw [Nat.card_eq_fintype_card]
  exact (NamedKey.count n m).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by
      have := R.grid
      have := R.pos
      have := R.digits
      omega))

omit R in
private theorem next {x k : ℕ} (h : x ≤ 2^k) : x+1 ≤ 2^(k+1) := by
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := k)
  omega

theorem raw_count (hn : n ≤ N) (hf : H.f < Packets.digits n) :
    Nat.card (SmallRaw n d M H) ≤ 2^(19*u) := by
  have hp := R.pos
  have hq : (perfect (m-d.val/2)).size ≤ 2^u :=
    (tree_bound m d.val).le.trans (Nat.pow_le_pow_right (by decide) R.grid)
  have he := (enlarged_spec N Q).1.trans R.input
  have hb : n + 2 ≤ 2^u := by omega
  have hc := letter_count R d H hf
  let A := Letters d M H × Fin (n+2)
  have ha : Fintype.card A ≤ 2^(6*u) := by
    rw [← Nat.card_eq_fintype_card]
    unfold A
    rw [Nat.card_prod,Nat.card_fin,show 6*u = 5*u+u by omega,pow_add]
    exact Nat.mul_le_mul hc hb


  rw [SmallRaw,Nat.card_prod,show 19*u = 17*u+2*u by omega,pow_add]
  apply Nat.mul_le_mul _ (transcript_count R d H)
  rw [Nat.card_eq_fintype_card]
  apply (Panel.card_le 2).trans
  rw [Fintype.card_fin]
  have hk : (perfect (m-d.val/2)).size * Fintype.card A ≤ 2^(u+6*u) := by
    rw [pow_add]
    exact Nat.mul_le_mul hq ha
  have hh := Nat.pow_le_pow_left (next hk) 2
  rw [← pow_mul] at hh
  exact (next hh).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

end
end IntervalSums.Upper.NamedKey.GridFit.Origin

