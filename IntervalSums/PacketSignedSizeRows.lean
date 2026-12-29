/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketSignedEstimate
public import IntervalSums.PacketSignedSiteRecords
public import IntervalSums.SourceSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A shared bound for the raw observations

An address or a site uses the top occurrence of its distance. We embed
the seed, an individual marked answer and that occurrence's transcript
simultaneously into one constant-header catalogue. Two marked answers
then cost at most a square of the catalogue size.
-/
noncomputable section

open Classical Finset
namespace IntervalSums.TurnRead.Physical.Direct
open Upper Upper.NamedKey Upper.NamedKey.GridFit Upper.NamedKey.ExpandedPositions
open RankData Mixed Lower Comparison.Pivot.Band
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
open Anchor.Subdivision

variable {m n M : ℕ} (d : Fin (Full.cap m)) (H : PhysicalHeader)

def allHeaders (m : ℕ) (H : PhysicalHeader) : PhysicalHeaders m :=
  ⟨fun _ _ => H,fun _ _ => H,fun _ _ _ => H⟩

abbrev RawCatalogue (n m M : ℕ) (H : PhysicalHeader) :=
  Catalogue (n := n) (m := m) (P := M) (r := 1)
    (fun _ => family m) (fun _ => allHeaders m H)

private abbrev Reply (d : Fin (Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  LeafName (perfect (m-d.val/2)).size (D M d.val) H.f × Comparison.Number H.d

private abbrev Mark (d : Fin (Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  Option (Fin (perfect (m-d.val/2)).size × Reply d M H)

private abbrev Transcript (d : Fin (Full.cap m)) (M : ℕ) (H : PhysicalHeader) :=
  (Origin.topRow d).PhysicalRow M d.val H

private theorem raw_eq : Origin.RawColumns d M H =
    (Labels.Multi.Panel (Fin (perfect (m-d.val/2)).size) (Reply d M H) 2 ×
    Option (Transcript d M H)) := by
  have he : (Origin.topRow d).excess = 0 := by
    change (m-d.val/2) - Nat.log 2 (2^(m-d.val/2)) = 0
    rw [Nat.log_pow (by decide : 1 < 2),Nat.sub_self]
  unfold Transcript Allocation.PhysicalRow Cells.Naming.Row
  rw [he]
  rfl


private def saveMark (hd : H.d = Anchor.localBits (D M d.val))
    (hf : H.f < Packets.digits n) : Mark d M H → Slots n m M 1
  | none => (fun _ => none, fun _ => default)
  | some (i,a,y) =>
    (fun _ => some (RawKey.ofPivot d 0 (.inl 0) 0 i (hd ▸ y)),
     fun _ => NamedKey.encode (tree_bound m d.val) hf a)

set_option maxHeartbeats 600000 in
private theorem mark_inj (hd : H.d = Anchor.localBits (D M d.val))
    (hf : H.f < Packets.digits n) : Function.Injective (saveMark d H hd hf) := by
  rcases H with ⟨e,f,c⟩
  change e = _ at hd
  subst e
  intro u v h
  have he := congrFun (congrArg Prod.fst h) 0
  have ha := congrFun (congrArg Prod.snd h) 0
  rcases u with _|⟨i,a,y⟩ <;> rcases v with _|⟨j,b,z⟩
  · rfl
  · have hn := congrArg Option.isSome he
    exact Bool.false_ne_true hn |>.elim
  · have hn := congrArg Option.isSome he
    exact Bool.false_ne_true hn.symm |>.elim
  have hp : (RawKey.pivot m d i,y) = (RawKey.pivot m d j,z) :=
    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj
      (eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2)).2).2).2
  exact congrArg some (Prod.ext ((RawKey.pivot m d).injective (Prod.mk.inj hp).1)
    (Prod.ext (NamedKey.encode_injective (tree_bound m d.val) hf ha) (Prod.mk.inj hp).2))

set_option maxHeartbeats 600000 in
private theorem together (hd : H.d = Anchor.localBits (D M d.val))
    (hf : H.f < Packets.digits n) :
    Nat.card (PhysicalSeeds m M) * (Nat.card (Mark d M H) * Nat.card (Transcript d M H)) ≤
      Nat.card (RawCatalogue n m M H) := by
  let F := family m
  let R := allHeaders m H
  let Y : ∀ i, Row F R M i := fun i =>
    emptyRow (RawRole.allocation F i.2) (RawRole.header R i.2) M i.1
  let save : PhysicalSeeds m M × Mark d M H × Transcript d M H → RawCatalogue n m M H :=
    fun p => ⟨(Classical.choice inferInstance,p.1),saveMark d H hd hf p.2.1,
      rowsOf F R (Function.update Y (Origin.top d) p.2.2)⟩
  have hs : Function.Injective save := by
    rintro ⟨s,u,v⟩ ⟨s',u',v'⟩ he
    have h₁ := congrArg (fun z : RawCatalogue n m M H => z.1.2) he
    have h₂ := congrArg (fun z : RawCatalogue n m M H => z.2.1) he
    have h₃ := congrArg (fun z : RawCatalogue n m M H => z.2.2) he
    have h₄ := congrFun (rowsOf_inj F R h₃) (Origin.top d)
    simp only [Function.update_self] at h₄
    exact Prod.ext h₁ (Prod.ext (mark_inj d H hd hf h₂) h₄)
  letI : Finite (RawCatalogue n m M H) := finiteCatalogue _ _
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective save hs

private theorem sq_sum (s x y C : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hs : 1 ≤ s)
    (h : s*(x*y) ≤ C) : s * ((x^2 + 1)*(y+1)) ≤ 4*C^2 := by
  have ha (j : ℕ) (hj : 1 ≤ j) : j ≤ j^2 := by
    simpa [sq] using Nat.mul_le_mul_left j hj
  calc
    _ ≤ s^2 * ((2*x^2)*(2*y^2)) := by
      have := ha x hx
      have := ha y hy
      exact Nat.mul_le_mul (ha _ hs) (Nat.mul_le_mul (by omega) (by omega))
    _ = 4*(s*(x*y))^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

private theorem card_opt (X : Type) [Finite X] :
    Nat.card (Option X) = Nat.card X + 1 := by
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]

set_option maxHeartbeats 600000 in
theorem rows_size (hd : H.d = Anchor.localBits (D M d.val))
    (hf : H.f < Packets.digits n) :
    Nat.card (PhysicalSeeds m M) * Nat.card (Origin.RawColumns d M H) ≤
      4 * (Nat.card (RawCatalogue n m M H))^2 := by
  letI : Finite (Transcript d M H) := ((Origin.topRow d).physical_bound M d.val H).1
  letI : Nonempty (Transcript d M H) := ⟨emptyRow (Origin.topRow d) H M d.val⟩
  have he := together d H hd hf
  have hp := sq_sum _ _ _ _ Nat.card_pos Nat.card_pos Nat.card_pos he
  rw [raw_eq,Nat.card_prod,card_opt]
  apply le_trans _ hp
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  unfold Mark
  rw [card_opt,Nat.card_prod]
  simp only [Nat.card_eq_fintype_card]
  exact Labels.Multi.Panel.card_le 2

end IntervalSums.TurnRead.Physical.Direct
