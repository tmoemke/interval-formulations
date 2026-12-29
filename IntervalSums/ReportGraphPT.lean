/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing vertices and arcs from the original path graph -/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
open Machine.Path.Counter Adaptive.Cap
noncomputable section
set_option maxHeartbeats 750000

variable {ι : Type} {R n B q : ι → ℕ} {x : ι → Tape}
    {V G I : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}
    {T : (i : ι) → Tables Unit (I i)}
    {e : (i : ι) → Letter (G i) (n i) (B i)}

theorem len_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (n i+1)) :=
  num_pt (fun i => (p i).plan 0) h.left.left

theorem size_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (n i)) :=
  (upto_pt (raw_pt h)).ticksNat
    ((len_pt h).count_bound.mono fun _ => Nat.le_succ _)

theorem states_bound (h : PT R x (fun i => (p i).input))
    (hb : Bound R (fun i => 2^(B i))) :
    Bound R (fun i => count (n i) (B i) singleton.data.length) := by
  apply ((len_pt h).count_bound.mul hb).mono
  intro i
  change ((n i+1)*2^B i)^1 ≤ _
  rw [pow_one]

theorem es_pt (h : PT R x (fun i => (p i).input))
    (hb : Bound R (fun i => 2^(B i)))
    (hw : PT R x (fun i => field (B i))) :
    PT R x (fun i => table (name (p i)) ((p i).esList (B i)).data) := by
  have g : PT R x (fun i => table (p i).edge (p i).gs.data) :=
    base_edges (fun i => (p i).plan 0) h.left.left
  have j := range_fin_pt ticks (Lists.range_pt (len_pt h))
  have a := edges_pt (cs := fun _ => singleton) (gs := fun i => (p i).gs)
    (name := fun i => (p i).edge) (size_pt h) ((hw.ticksNat (hb.mono (fun _ => Nat.lt_two_pow_self.le))).powTwo.ticksNat hb)
    (PT.const h.input (ticks 1)) (states_bound h hb) g
  exact product_pt j a

theorem vs_pt (h : PT R x (fun i => (p i).input))
    (hb : Bound R (fun i => 2^(B i)))
    (hw : PT R x (fun i => field (B i))) :
    PT R x (fun i => table (p i).vertex ((p i).vsList (B i)).data) := by
  have v : PT R x (fun i => table (p i).node (p i).vs.data) := h.right.right.left
  have a := states_pt (cs := fun _ => singleton) (size_pt h) ((hw.ticksNat (hb.mono (fun _ => Nat.lt_two_pow_self.le))).powTwo.ticksNat hb)
    (PT.const h.input (ticks 1)) (states_bound h hb)
  have s := ((len_pt h).append (PT.const h.input (ticks 1))).eq (fun i => ticks_append _ _)
  have j := range_fin_pt ticks (Lists.range_pt s)
  have b := PT.const h.input (table (fun u : Bool => [u]) flags.data)
  exact product_pt j (product_pt (product_pt v a) b)

theorem nodes_pt (h : PT R x (fun i => (p i).input))
    (hb : Bound R (fun i => 2^(B i)))
    (hw : PT R x (fun i => field (B i))) :
    PT R x (fun i => table ((p i).graph (B i) (q i) (T i)).node ((p i).vsList (B i)).data) := by
  let l := fun i => ((p i).vsList (B i)).data
  let ix := fun j : StepIndex l => j.1
  have v := vs_pt h hb hw
  have z := v.localInput
  have a := z.left.left.countNat
  have s := Adaptive.same_pt a (PT.const z.input (field 0))
  have t := Adaptive.same_pt a (z.right.comp ((len_pt h).pull ix)).countNat
  have b := t.ite z.left.right.right (PT.const z.input [false])
  apply v.tabulate
  apply (z.left.pair (s.pair b)).eq
  intro j
  change _ = Frame.encode _ (Frame.encode [_] [_ && _])
  cases decide ((record l j).1.val = n j.1+1) <;> rfl

theorem edge_pt (h : PT R x (fun i => (p i).input))
    (hq : PT R x (fun i => ticks (q i)))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i).source (T i)))
    (he : PT R x (fun i => name (p i) (e i))) :
    PT R x (fun i => ((p i).graph (B i) (q i) (T i)).edge (name (p i)) (e i)) := by
  have a := entry_pt (fun i => (p i).plan (B i)) (e := fun i => (e i).2) (j := fun i => (e i).1)
    h.left.left he.left he.right (PT.const he.input (ratField 0))
  have b := penalty_pt (p := fun i => (p i).source) (j := fun i => (e i).1)
    (e := fun i => (e i).2) hl he.left hb (unit_weights (raw_pt h)) he.right
  have ok : PT R x (fun i => [((p i).plan (B i)).plan.allow (e i).1 (e i).2]) := a.right.right.right.left
  have mark := Adaptive.same_pt hq.countNat (PT.const h.input (field 0))
  have u : PT R x (fun i => [(p i).usable (q i) (T i) (e i)]) := by
    apply (mark.ite (ok.ite (b.eqRat (PT.const h.input (ratField 0)))
      (PT.const h.input [false])) ok).eq
    intro i
    simp only [Raw.usable,decide_eq_true_eq]
    split_ifs <;> rfl
  have j := he.left
  have k := (j.append (PT.const h.input (ticks 1))).eq (fun i => ticks_append _ _)
  have src := j.pair (a.right.left.pair (PT.const h.input [true]))
  have dst := k.pair (a.right.right.left.pair u)
  exact (he.pair (src.pair (dst.pair he))).eq fun i => (Raw.edge_eq ..).symm

end
end IntervalSums.ReportRaw
