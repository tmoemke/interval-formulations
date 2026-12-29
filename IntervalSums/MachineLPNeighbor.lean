/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPAdjacent
public import IntervalSums.MachineOrdChecks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Six-state tests of a neighboring dyadic bucket -/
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

variable {t : (i : ι) → Fin (n i+1)} {h : ι → ℕ}
    {missing right : ι → Bool} {p q : ι → ℕ → ℕ → Bool}

open RankData.Adjacent

theorem neighbor (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hr : PT R x (fun i => [right i])) (hm : PT R x (fun i => [missing i]))
    (hp : Range R x p) :
    Prepared R x (label) (fun i => (machine (h i) (t i) (right i) (missing i) (p i)).table) := by
  refine ⟨fun _ => ReaderData.prodOrder flags (ReaderData.optOrder flags),fun _ => adjacent,?_⟩
  constructor
  · exact fun _ => adjacent_inj
  · exact PT.const ht.input _
  · intro κ ix y v hy hv
    exact (last (hy.comp (hm.pull ix)) hv).boolRat
  · intro κ ix y v a hy hv ha
    unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
    dsimp only at hv
    have st := hv.left.left
    exact indicator ha (start (hy.comp (hm.pull ix)) (Range.comp (Range.pull hp ix) hy)
      st.ordLo st.ordHi.nextTicks)
  · intro κ ix y v a b hy hv ha hb
    unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
    dsimp only at hv
    have st := hv.left.left
    have cmp := st.ordLevel.countNat.decNatEq (hy.comp (hh.pull ix)).countNat
    have init := start (hy.comp (hm.pull ix)) (Range.comp (Range.pull hp ix) hy) st.ordLo st.ordHi.nextTicks
    have vac := vacancy (hy.comp (hm.pull ix))
    have left := combine (hy.comp (hr.pull ix)) (hy.comp (ht.pull ix)) st.ordHi.nextTicks hb vac
    have right := combine (hy.comp (hr.pull ix)) (hy.comp (ht.pull ix)) st.ordLo vac hb
    apply indicator ha
    apply hv.left.right.left.byMove
    · intro κ' f eq
      exact (init.pull f).eq (fun j => by simp only [Function.comp_apply,machine,eq,ite_self,initial])
    · intro κ' f eq
      exact ((cmp.caseTape init left).pull f).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])
    · intro κ' f eq
      exact ((cmp.caseTape init right).pull f).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])
    · intro κ' f z a eq hz ha
      exact (init.pull f).eq (fun j => by simp only [Function.comp_apply,machine,eq,ite_self,initial])
  · intro κ ix y v a b c hy hv ha hb hc
    unfold LPPT.tuple LPPT.candidate Enumerate.Turn.eraseTuple Catalog.base pairKey at hv
    dsimp only at hv
    have st := hv.left.left
    have cmp := st.ordLevel.countNat.decNatEq (hy.comp (hh.pull ix)).countNat
    have init := start (hy.comp (hm.pull ix)) (Range.comp (Range.pull hp ix) hy) st.ordLo st.ordHi.nextTicks
    have vac := vacancy (hy.comp (hm.pull ix))
    have other := cmp.caseTape init vac
    apply indicator ha
    apply hv.left.right.left.byMove
    · intro κ' f eq
      exact (other.pull f).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])
    · intro κ' f eq
      exact (other.pull f).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])
    · intro κ' f eq
      exact (other.pull f).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])
    · intro κ' f z a eq hz ga
      have step := combine ((hy.comp (hr.pull ix)).pull f) ((hy.comp (ht.pull ix)).pull f)
        hz.nextTicks (hb.pull f) (hc.pull f)
      exact ((cmp.pull f).caseTape (init.pull f) step).eq (fun j => by
        simp only [Function.comp_apply,machine,eq,initial,apply_ite adjacent])

end IntervalSums.Machine.Gate
