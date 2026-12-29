/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorColumns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing the sparse incidence and readout data

The tape starts with the rational bound and one network with a charge
coefficient on each edge. Each additional network lists one row of
the score projection in the same order. An edge record names both
endpoints, the original arc and the states, and has an availability
bit. A zero bound selects the uniform case, where any edge of positive
charge is forbidden. These conventions use the same sparse incidence
format as the signed optimizer.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass Path.Counter

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n) (B : ℕ)

def network (r : Fin (n+1) → Edge G C p.u B → ℚ) : Layout V G C p.u B n :=
  ⟨p.cs,p.gs,p.ck,p.node,p.edge,p.ck_inj,p.node_inj,p.edge_inj,p.P.graph.src,
    p.P.graph.dst,p.check,p.P.inc,r⟩

def tape [Fintype I] [Fintype C] [DecidableEq C] (T : Tables C I)
    (μ : I → ℚ) (δ : ℚ) :=
  Frame.encode (ratField δ) (Frame.encode (network p B (penalty p T μ)).plan.input
    (table (fun d => (network p B (estimate p T d)).plan.input) p.ds.data))

def states [Fintype C] := Path.Counter.count p.u B (Fintype.card C)
end

theorem upto_pt (h : PT R x (fun i => data (p i))) : PT R x (fun i => field (p i).u) := by
  unfold data at h
  exact lastSlot h.right.right.right.left

variable [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]

theorem plan_pt (r : (i : ι) → Fin (n i+1) → Edge (G i) (C i) (p i).u (B i) → ℚ)
    (h : PT R x (fun i => data (p i))) (hw : PT R x (fun i => field (B i)))
    (hs : Bound R (fun i => states (p i) (B i)))
    (hr : Local (fun i => network (p i) (B i) (r i)) R x) :
    PT R x (fun i => (network (p i) (B i) (r i)).plan.input) := by
  have hu := upto_pt h
  unfold data at h
  exact Path.Counter.graph_pt _ h.left hu hw (hs.mono (by
    intro i
    change Path.Counter.count _ _ (p i).cs.data.length ≤ _
    rw [(Signed.ordered (p i).cs).length]
    exact le_rfl)) hr

theorem row_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => field (B i))) (hs : Bound R (fun i => states (p i) (B i)))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i) (T i)))
    (ha : PT R x (fun i => address (p i) (d i))) :
    PT R x (fun i => (network (p i) (B i) (estimate (p i) (T i) (d i))).plan.input) := by
  apply plan_pt _ h hw hs
  intro κ ix y j e hy hj hedge
  exact estimate_pt (e := e) (j := j) (Reward.reindex he ix)
    (fun s => hl (ix s)) hj (hy.comp (hb.pull ix)) (hy.comp (ha.pull ix)) hedge

variable [∀ i, Fintype (I i)] {δ : ι → ℚ}

theorem graph_pt (he : Signed.evaluator p) (h : PT R x (fun i => data (p i)))
    (hw : PT R x (fun i => field (B i))) (hs : Bound R (fun i => states (p i) (B i)))
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hb : PT R x (fun i => book (p i) (T i)))
    (hm : PT R x (fun i => weights (p i) (μ i)))
    (hδ : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => tape (p i) (B i) (T i) (μ i) (δ i)) := by
  have hc : PT R x (fun i => (network (p i) (B i) (penalty (p i) (T i) (μ i))).plan.input) := by
    apply plan_pt _ h hw hs
    intro κ ix y j e hy hj hedge
    exact penalty_pt (p := fun s => p (ix s)) (e := e) (j := j) (fun s => hl (ix s))
      hj (hy.comp (hb.pull ix)) (hy.comp (hm.pull ix)) hedge
  have t := h
  unfold data at t
  have hd := t.right.right.right.right.right
  let ds := fun i => (p i).ds.data
  let idx := fun s : StepIndex ds => s.1
  have z := hd.localInput
  have f := row_pt (p := fun s => p (idx s)) (d := record ds)
    (Reward.reindex he idx) (z.right.comp (h.pull idx)) (z.right.comp (hw.pull idx))
    (hs.pull idx) (fun s => hl (idx s)) (z.right.comp (hb.pull idx)) z.left
  exact hδ.pair (hc.pair (hd.tabulate _ f))

end IntervalSums.Machine.VectorLP
