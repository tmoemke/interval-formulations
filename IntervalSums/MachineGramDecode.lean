/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramCheck

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Producing a request from a comparison pattern -/
namespace IntervalSums.Machine

theorem PT.writeVec {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {A : (i : ι) → Fin (n i) → Type}
    (h : PT R x (fun i => ticks (n i)))
    (e : (i : ι) → ∀ j, A i j → Tape) (v : (i : ι) → ∀ j, A i j)
    (body : ∀ {κ : Type} (ix : κ → ι) (j : (k : κ) → Fin (n (ix k))) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun k => ticks (j k).val) →
      PT (R ∘ ix) y (fun k => e (ix k) (j k) (v (ix k) (j k)))) :
    PT R x (fun i => Catalog.vec (e i) (v i)) :=
  h.finRows.tabulate _ (body (fun j : Catalog.Axis n => j.1) (Catalog.atAxis n) _
    h.finRows.localInput.right h.finRows.localInput.left)

namespace Probes
open Catalog Comparison Words.Dimensions
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R h T : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Cell} {u : (i : ι) → Fin (T i)}
    {f : (i : ι) → Fin (T i) → Outcomes}
    {v : (i : ι) → Probe (T i)} {r : ι → Option Reply}

theorem length_pt (j : TestNo) (hc : PT R x (fun i => cell (c i)))
    (hb : Bound R (fun i => 2^(c i).level)) :
    PT R x (fun i => ticks (lengthAt (c i) j)) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
  rcases hj with rfl | rfl | rfl
  · exact hc.left
  · exact tick_add hc.left (hc.right.powTwo.ticksNat hb)
  · have k := Words.Threshold.tick_sub hc.right (b := fun _ => 1) (PT.const hc.input _)
    exact tick_add hc.left (k.powTwo.ticksNat (hb.mono
      (fun i => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))

theorem address_pt (j : TestNo) (hh : PT R x (fun i => ticks (h i)))
    (hf : PT R x (fun i => vec (fun _ => triple) (f i)))
    (hu : PT R x (fun i => ticks (u i).val)) (hb : Bound R (fun i => 2^h i)) :
    PT R x (fun i => probe (addresses (h i) (path (f i)) (.inl (u i,j)))) := by
  have hv := trace_pt hh hf hu hb
  have hl := length_pt j hv (hb.mono (by
    intro i
    rw [trace_eq]
    exact Nat.pow_le_pow_right (by decide) (level_le (fold_valid .root _))))
  exact (PT.const hh.input [true]).pair (hu.pair ((PT.const hh.input (fin j)).pair hl))

theorem append_reply (hv : PT R x (fun i => probe (v i)))
    (hr : PT R x (fun i => opt fin (r i))) :
    PT R x (fun i => opt (pairKey probe fin) ((r i).map (fun b => (v i,b)))) := by
  apply hr.byOption
  · intro κ ix he
    exact (PT.const (hr.pull ix).input [false]).eq (by intro j; rw [Function.comp_apply,he]; rfl)
  · intro κ ix b he h
    exact ((PT.const h.input [true]).append ((hv.pull ix).pair h)).eq
      (by intro j; rw [Function.comp_apply,he]; rfl)

theorem decode_pt {a : (i : ι) → Code (T i)}
    (hh : PT R x (fun i => ticks (h i))) (hb : Bound R (fun i => 2^h i))
    (ha : PT R x (fun i => (GramLP.patterns (T i)).code (a i))) :
    PT R x (fun i => query (decode (h i) (a i))) := by
  have g : PT R x (fun i => Frame.encode (vec (fun _ => triple) (a i).1)
      (vector (opt fin) (a i).2)) := ha
  have f := g.left
  have r := g.right
  have last : PT R x (fun i => probe (addresses (h i) (path (a i).1) (.inr ()))) :=
    (PT.const hh.input [false]).pair (final_pt hh f hb)
  have tail := append_reply last r.right
  have t := f
  unfold vec at t
  have ht := t.size.eq (z := fun i => ticks (T i)) (by simp)
  have first := ht.writeVec (A := fun i _ => TestNo → Option (Probe (T i) × Reply))
    (fun _ _ => vec (fun _ => opt (pairKey probe fin)))
    (fun i k j => decode (h i) (a i) (.inl (k,j))) (by
      intro κ ix u y z hu
      have m := z.comp (r.left.pull ix)
      unfold vec at m
      have l := m.finIndex hu
      apply PT.fixedTab (List.finRange 3) _ z.input
      intro j
      have val := l.finAt j
      exact append_reply (address_pt j (z.comp (hh.pull ix)) (z.comp (f.pull ix)) hu (hb.pull ix)) val)
  exact first.pair tail

end Probes
end IntervalSums.Machine
