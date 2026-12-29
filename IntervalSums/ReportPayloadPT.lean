/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportTable
public import IntervalSums.ReportRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Printing the service payload and rational reports -/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
noncomputable section
set_option maxHeartbeats 650000

variable {ι : Type} {R n B q : ι → ℕ} {x : ι → Tape}
    {V G I : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}
    {T : (i : ι) → Tables Unit (I i)}
    {e : (i : ι) → Letter (G i) (n i) (B i)}

theorem raw_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => data (p i).source) := h.left

theorem weights_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => weights (p i).source (p i).μ) := h.right.left

theorem book_pt (h : PT R x (fun i => (p i).input))
    (hq : PT R x (fun i => ticks (q i)))
    (hb : Bound R (fun i => 2^(p i).bits (q i))) :
    PT R x (fun i => book (p i).source ((p i).tables (q i))) := by
  have t := raw_pt h
  apply (Adaptive.same_pt hq.countNat (PT.const h.input (field 0))).split
  · have g := ((epsilon t).divRat (b := fun _ => 4) (PT.const h.input _)).powRat hq
    have d := finite_book (t.pull (fun j : {i // decide (q i = 0) = false} => j.val))
      ((weights_pt h).pull Subtype.val) (g.pull Subtype.val)
      ((hb.pull Subtype.val).mono (by
        intro j; have e : q j.val ≠ 0 := by simpa using j.property
        simp [Raw.bits,e]))
    apply d.eq
    intro j; have e : q j.val ≠ 0 := by simpa using j.property
    simp [Raw.tables,e]
  · have d := exact_book (t.pull (fun j : {i // decide (q i = 0) = true} => j.val))
      ((hb.pull Subtype.val).mono (by
        intro j; have e : q j.val = 0 := by simpa using j.property
        simp [Raw.bits,e]))
    apply d.eq
    intro j; have e : q j.val = 0 := by simpa using j.property
    simp [Raw.tables,e]

def name {V G I : Type} [Fintype I] {n B : ℕ} (p : Raw V G I n)
    (e : Letter G n B) :=
  Frame.encode (ticks e.1.val) (Path.Counter.edgeName p.edge singleton.data e.2)

theorem score_pt (ev : Evaluator p) (h : PT R x (fun i => (p i).input))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i).source (T i)))
    (he : PT R x (fun i => name (p i) (e i))) :
    PT R x (fun i => ((p i).payload (B i) (T i)).score (e i)) := by
  let qs := fun i => (questions (I i)).data
  let ix := fun j : StepIndex qs => j.1
  have a : PT R x (fun i => assoc (p i).key (p i).scoreCode (qs i)) :=
    h.right.right.right.right.right
  have b : PT R x (fun i => table (p i).key (qs i)) := (raw_pt h).right.left
  have z := b.localInput
  have g := (z.right.comp (a.pull ix)).lookup (v := record qs) z.left
    (fun j _ t => (p (ix j)).ki t) (fun j => (questions _).nodup) (fun j => record_mem qs j)
  have w := argument_pt (p := fun j => p (ix j)) (e := fun j => e (ix j))
    (q := record qs) (T := fun j => T (ix j)) (fun j => hl (ix j))
    (z.right.comp (he.left.pull ix)) (z.right.comp (hb.pull ix)) z.left
    (z.right.comp (he.right.pull ix))
  have u := g.pair w
  have val := u.comp ((ev ix (record qs)
    (fun j => (p (ix j)).argument (T (ix j)) (record qs j) (e (ix j)))
    (fun j => Raw.inside ..)).relax u.output)
  exact b.tabulate (fun i j => Frame.encode ((p i).key j)
    (ratField ((p i).value j ((p i).argument (T i) j (e i))))) (z.left.pair val)

theorem letter_pt (ev : Evaluator p) (h : PT R x (fun i => (p i).input))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i).source (T i)))
    (he : PT R x (fun i => name (p i) (e i))) :
    PT R x (fun i => ((p i).payload (B i) (T i)).letter (name (p i)) (e i)) := by
  have a := h.right.right.right.left
  have g := a.lookup (v := fun i => (e i).2.1) he.right.left
    (fun i _ t => (p i).ei t) (fun i => (p i).gs.nodup) (fun i => (p i).gs.complete _)
  have c := penalty_pt (p := fun i => (p i).source) (j := fun i => (e i).1)
    (e := fun i => (e i).2) hl he.left hb (weights_pt h) he.right
  exact he.pair (he.left.countNat.pair (he.right.left.pair
    (g.pair (c.pair (score_pt ev h hl hb he)))))

theorem payload_pt (ev : Evaluator p) (h : PT R x (fun i => (p i).input))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i).source (T i)))
    {es : (i : ι) → List (Letter (G i) (n i) (B i))}
    (he : PT R x (fun i => table (name (p i)) (es i))) :
    PT R x (fun i => ((p i).payload (B i) (T i)).input (name (p i)) (es i)) := by
  let ix := fun j : StepIndex es => j.1
  have z := he.localInput
  have d := letter_pt (e := record es) (T := fun j => T (ix j)) (ev.pull ix)
    (z.right.comp (h.pull ix)) (fun j => hl (ix j)) (z.right.comp (hb.pull ix)) z.left
  exact h.right.right.right.right.left.pair
    (he.tabulate (fun i => ((p i).payload (B i) (T i)).letter (name (p i))) d)
end
end IntervalSums.ReportRaw
