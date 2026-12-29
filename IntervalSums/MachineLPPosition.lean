/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPUp
public import IntervalSums.MachineSingleKeys

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Numbering and unnumbering expanded tape addresses -/
namespace IntervalSums.Machine.Gate
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions Words.Dimensions RankData
open TurnRead.Physical.Build.Closed

variable {b : ι → Fin 16} {d : (i : ι) → Fin (Full.cap (m i))} {C : ι → Cuts}
    {u : ι → ℕ} {a : (i : ι) → ShortHeader.Query (m i)}

def raw {m : ℕ} {d : Fin (Full.cap m)} : RawRole m d → Tape :=
  sumKey Catalog.fin (sumKey Catalog.fin (pairKey Catalog.fin Catalog.fin))

def source {m : ℕ} (j : Source m) := Frame.encode (Catalog.fin j.1) (raw j.2)

def span (m d : ℕ) := (1+d)+((m+1)+(m+1)*(m+1))
def rank {m : ℕ} {d : Fin (Full.cap m)} : RawRole m d → ℕ
  | .inl t => t.val
  | .inr (.inl t) => (1+d.val)+t.val
  | .inr (.inr (t,l)) => (1+d.val)+((m+1)+(l.val+(m+1)*t.val))

theorem cast_eq {a b : ℕ} {A : Type} (h : (A ≃ Fin a) = (A ≃ Fin b))
    (ha : a = b) (f : A ≃ Fin b) (p : A) : (h.mpr f p).val = (f p).val := by
  subst b
  rfl

theorem pos_val {m : ℕ} (b : Fin 16) (j : Source m) :
    (position b j).val = rank j.2 + span m j.1.val * b.val := by
  change (numbering 16 j.1 (b,j.2)).val = _
  unfold numbering
  rw [cast_eq _ (by simp [RawRole])]
  rcases j with ⟨d,t|t|⟨t,l⟩⟩ <;> rfl


theorem span_pt (hm : PT R x (fun i => ticks (m i))) (hd : PT R x (fun i => Catalog.fin (d i))) :
    PT R x (fun i => ticks (span (m i) (d i).val)) :=
  tick_add (tick_add (a := fun _ => 1) (PT.const hm.input _) hd)
    (tick_add hm.nextTicks (tick_mul hm.nextTicks hm.nextTicks))

theorem rank_pt {t : (i : ι) → RawRole (m i) (d i)}
    (hm : PT R x (fun i => ticks (m i))) (hd : PT R x (fun i => Catalog.fin (d i)))
    (ht : PT R x (fun i => raw (t i))) : PT R x (fun i => ticks (rank (t i))) := by
  have above := tick_add (a := fun _ => 1) (PT.const hm.input _) hd
  unfold raw at ht
  apply Single.bySum ht
  · intro κ ix t eq ht
    simp only [Function.comp_def,eq,rank]
    exact ht
  · intro κ ix t eq ht
    apply Single.bySum ht
    · intro κ' j a e ha
      simp only [Function.comp_def,eq,e,rank]
      exact tick_add (above.pull (ix ∘ j)) ha
    intro κ' j a e ha
    simp only [Function.comp_def,eq,e,rank]
    have hn := hm.nextTicks.pull (ix ∘ j)
    exact tick_add (above.pull (ix ∘ j))
      (tick_add hn (tick_add ha.right (tick_mul hn ha.left)))

variable {j : (i : ι) → Source (m i)}

theorem pos_pt (hm : PT R x (fun i => ticks (m i))) (hb : PT R x (fun i => Catalog.fin (b i)))
    (hj : PT R x (fun i => source (j i))) :
    PT R x (fun i => Catalog.fin (position (b i) (j i))) := by
  unfold source at hj
  exact (tick_add (rank_pt hm hj.left hj.right) (tick_mul (span_pt hm hj.left) hb)).eq
    (fun i => by rw [Catalog.fin,pos_val])

def rawOrder {m : ℕ} (d : Fin (Full.cap m)) : Enumerate.Input (RawRole m d) :=
  sumOrder (finOrder _) (sumOrder (finOrder _) (ReaderData.prodOrder (finOrder _) (finOrder _)))

theorem raw_pt (hm : PT R x (fun i => ticks (m i))) (hd : PT R x (fun i => Catalog.fin (d i))) :
    PT R x (fun i => table raw (rawOrder (d i)).data) := by
  have above := tick_add (a := fun _ => 1) (PT.const hm.input _) hd
  have f := hm.nextTicks.finRows
  exact sumRows (ts := fun _ => finOrder _) (qs := fun _ =>
    sumOrder (finOrder _) (ReaderData.prodOrder (finOrder _) (finOrder _))) above.finRows
    (sumRows (ts := fun _ => finOrder _) (qs := fun _ =>
      ReaderData.prodOrder (finOrder _) (finOrder _)) f (f.depProduct f))

def layer {m : ℕ} (d : Fin (Full.cap m)) :=
  ReaderData.prodOrder (finOrder 16) (rawOrder d)

theorem indexRows (hm : PT R x (fun i => ticks (m i))) (hd : PT R x (fun i => Catalog.fin (d i))) :
    PT R x (fun i => assoc (fun v => Catalog.fin (index 16 (d i) v))
      (pairKey Catalog.fin raw) (layer (d i)).data) := by
  let l := fun i => (layer (d i)).data
  have g : PT R x (fun i => table (pairKey Catalog.fin raw) (l i)) :=
    (PT.const hm.input (ticks 16)).finRows.depProduct (raw_pt hm hd)
  have f := g.localInput
  let h := fun j : StepIndex l => j.1
  apply g.tabulate
  exact (pos_pt (j := fun z : StepIndex l => ⟨d z.1,(record l z).2⟩)
    (f.right.comp (hm.pull h)) f.left.left ((f.right.comp (hd.pull h)).pair f.left.right)).pair f.left

variable {z : (i : ι) → Fin (ExpandedPositions.width 16 (m i))}

theorem address_pt (hm : PT R x (fun i => ticks (m i))) (hd : PT R x (fun i => Catalog.fin (d i)))
    (hz : PT R x (fun i => Catalog.fin (z i))) :
    PT R x (fun i => Catalog.opt (pairKey Catalog.fin source) (address (e := 16) (z i) (d i))) := by
  have card : PT R x (fun i => ticks (Fintype.card (Fin 16 × RawRole (m i) (d i)))) :=
    (tick_mul (a := fun _ => 16) (PT.const hm.input _) (span_pt hm hd)).eq
      (fun i => by simp [RawRole,span])
  let valid := fun i => decide ((z i).val < Fintype.card (Fin 16 × RawRole (m i) (d i)))
  apply (hz.countNat.ltNat card.countNat).split
  · have eq (s : {i // valid i = false}) : ¬ (z s).val < Fintype.card (Fin 16 × RawRole (m s) (d s)) :=
      of_decide_eq_false s.property
    simp only [address,eq,dif_neg,not_false_eq_true,Catalog.opt]
    exact PT.const (hm.input.pull Subtype.val) _
  let ix := fun s : {i // valid i = true} => s.val
  have eq (s : {i // valid i = true}) : (z (ix s)).val < Fintype.card (Fin 16 × RawRole (m (ix s)) (d (ix s))) :=
    of_decide_eq_true s.property
  let v := fun s => (numbering 16 (d (ix s))).symm ⟨(z (ix s)).val,eq s⟩
  have key := (hz.pull ix).eq (z := fun s => Catalog.fin (index 16 (d (ix s)) (v s))) (by
    intro s
    change ticks (z (ix s)).val = ticks (numbering 16 (d (ix s)) (v s)).val
    dsimp only [v]
    rw [Equiv.apply_symm_apply])
  have g := (indexRows hm hd).pull ix
  have r := PT.ordAt (ys := fun s => layer (d (ix s))) (t := v) g key
    (fun _ => Catalog.fin_inj.comp (index 16 _).injective)
  apply ((PT.const r.input [true]).append (r.left.pair ((hd.pull ix).pair r.right))).eq
  intro s
  change _ = Catalog.opt (pairKey Catalog.fin source) (address (e := 16) (z (ix s)) (d (ix s)))
  rw [address,dif_pos (eq s)]
  rfl

end IntervalSums.Machine.Gate
