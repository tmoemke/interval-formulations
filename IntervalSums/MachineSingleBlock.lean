/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleShift
public import IntervalSums.GramBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Observations of both endpoints and the turn suffix at a cut -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {t : (i : ι) → Fin (n i+1)} {h : ι → ℕ}
    {g : (i : ι) → ℕ → ℕ → Fin (2^K i) → ℚ}

theorem observe_block (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hg : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (l r : κ → ℕ)
      (u : ∀ i, Fin (2^K (ix i))),
      PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => ticks (l i)) →
      PT (R ∘ ix) y (fun i => ticks (r i)) →
      PT (R ∘ ix) y (fun i => field (u i).val) →
      PT (R ∘ ix) y (fun i => ratField (g (ix i) (l i) (r i) (u i)))) :
    Observe R x (label) (fun i => Automaton.endpointPrice id (t i) (h i) (g i)) := by
  intro κ ix y v hy hv
  unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
  dsimp only at hv
  have st := hv.left.left
  have et := (hy.comp (ht.pull ix)).countNat
  have er := st.ordLevel.countNat.decNatEq (hy.comp (hh.pull ix)).countNat
  have span := (st.ordLo.countNat.decNatLe et).decAnd (et.decNatLe st.ordHi.countNat)
  have both := er.decAnd span
  apply hv.right.left.byOption
  · intro κ' j en
    exact (PT.const (hy.input.pull j) (ratField 0)).eq
      (fun z => by simp only [Function.comp_apply,endpointPrice,priceAt,en])
  · intro κ' j b en hb
    let r := ix ∘ j
    let u : (i : κ') → Fin (2^K (r i)) :=
      fun i => ⟨(b i).val % 2^K (r i),Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    unfold Catalog.fin at hb
    have hu := hg r _ _ _ u (hy.pull j) (st.ordLo.pull j) (st.ordHi.pull j)
      (hb.countNat.modNat ((hy.comp (hK.pull ix)).powTwo.pull j))
    exact ((both.pull j).decRat hu (b := fun _ => 0) (PT.const hb.input _)).eq
      (fun z => by simp only [Function.comp_apply,endpointPrice,priceAt,en,id_eq,Nat.lt_succ_iff,r,u])


theorem Prepared.blockAt (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hg : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (l r : κ → ℕ)
      (u : ∀ i, Fin (2^K (ix i))),
      PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun i => ticks (l i)) →
      PT (R ∘ ix) y (fun i => ticks (r i)) →
      PT (R ∘ ix) y (fun i => field (u i).val) →
      PT (R ∘ ix) y (fun i => ratField (g (ix i) (l i) (r i) (u i)))) :
    Prepared R x (label) (fun i => Automaton.blockAt id (t i) (h i) (g i)) := by
  exact Prepared.additive ht.input (observe_block ht hh hK hg)

theorem observe_price {g : (i : ι) → Fin (2^K i) → ℚ}
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hK : PT R x (fun i => ticks (K i))) (hg : Observe R x (fun _ q => field q.val) g) :
    Observe R x (label) (fun i => Automaton.priceAt id (t i) (h i) (g i)) :=
  observe_block (g := fun i _ _ => g i) ht hh hK
    (fun ix y _ _ u hy _ _ hu => hg ix y u hy hu)

end IntervalSums.Machine.Single
