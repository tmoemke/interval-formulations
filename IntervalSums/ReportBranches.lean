/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportGraphPT
public import IntervalSums.MixedCodes
public import IntervalSums.AdaptiveTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # From binary path data to the two inputs for the product grammar -/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
open Machine.Path.Counter Adaptive.Cap
noncomputable section
set_option maxHeartbeats 800000

namespace Raw
variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)
def reportGraph (q : ℕ) := p.graph (p.bits q) q (p.tables q)
def scores (q : ℕ) := p.payload (p.bits q) (p.tables q)
def config (c : ℕ) (hc : 0 < c) : Config n := Config.standard n c p.X.u hc
def instanceOf [DecidableEq I] (q c : ℕ) (hc : 0 < c) : MixedPivot.Case :=
  ⟨V,G,I,n,p.X,inferInstance,inferInstance,p.bits q,p.ε,p.tables q,p.μR,
    p.config c hc,p.scores q,name p,(p.reportGraph q).es,p.ai⟩

def capacities := table (fun j : Fin (n+1) => Frame.encode (field j.val) (field (p.X.u j.val)))
  (List.finRange (n+1))

def sourceTape (c : ℕ) := Frame.encode p.input (Frame.encode (field c) p.capacities)

def budget (q : ℕ) := if q = 0 then (0 : ℚ) else (p.ε/4)^q
theorem budget_eq (q : ℕ) : (p.budget q : ℝ) = MixedTransfer.budget p.ε q := by
  unfold budget MixedTransfer.budget
  split <;> simp
end Raw

variable {ι : Type} {R n c q : ι → ℕ} {x : ι → Tape}
    {V G I : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}

theorem bits_pt (h : PT R x (fun i => (p i).input)) (hq : PT R x (fun i => ticks (q i))) :
    PT R x (fun i => field ((p i).bits (q i))) := by
  have t := raw_pt h
  have he := epsilon t
  have hd := (he.divRat (b := fun _ => 4) (PT.const h.input _)).powRat hq
  have hu := VectorBudget.uniformPT (upto_pt t) he
  have hf := VectorBudget.finitePT (upto_pt t) (queries t) (dimension t) he hd
  apply ((Adaptive.same_pt hq.countNat (PT.const h.input (field 0))).ite hu hf).eq
  intro i
  simp only [Raw.bits,decide_eq_true_eq]
  split <;> rfl

theorem graph_pt (h : PT R x (fun i => (p i).input)) (hq : PT R x (fun i => ticks (q i)))
    (hb : Bound R (fun i => 2^(p i).bits (q i))) :
    PT R x (fun i => ((p i).reportGraph (q i)).input (name (p i))) := by
  have hw := bits_pt h hq
  have a := es_pt h hb hw
  have u := book_pt h hq hb
  let l := fun i => ((p i).esList ((p i).bits (q i))).data
  let ix := fun j : StepIndex l => j.1
  have z := a.localInput
  have b := edge_pt (p := fun j => p (ix j)) (e := record l)
    (T := fun j => (p (ix j)).tables (q (ix j))) (z.right.comp (h.pull ix))
    (z.right.comp (hq.pull ix)) (fun j => (p (ix j)).lengths _)
    (z.right.comp (u.pull ix)) z.left
  exact (nodes_pt (q := q) (T := fun i => (p i).tables (q i)) h hb hw).pair
    (a.tabulate (fun i => ((p i).reportGraph (q i)).edge (name (p i))) b)

theorem scores_pt (ev : Evaluator p) (h : PT R x (fun i => (p i).input))
    (hq : PT R x (fun i => ticks (q i))) (hb : Bound R (fun i => 2^(p i).bits (q i))) :
    PT R x (fun i => ((p i).scores (q i)).input (name (p i)) ((p i).reportGraph (q i)).es.data) :=
  payload_pt ev h (fun i => (p i).lengths _) (book_pt h hq hb) (es_pt h hb (bits_pt h hq))

theorem budget_pt (h : PT R x (fun i => (p i).input)) (hq : PT R x (fun i => ticks (q i))) :
    PT R x (fun i => ratField ((p i).budget (q i))) := by
  have e : PT R x (fun i => ratField ((p i).ε/2)) := epsilon (raw_pt h)
  have f := (e.divRat (PT.const h.input (ratField 2))).powRat hq
  apply ((Adaptive.same_pt hq.countNat (PT.const h.input (field 0))).ite
    (PT.const h.input (ratField 0)) f).eq
  intro i
  simp only [Raw.budget,decide_eq_true_eq,show (p i).ε/2/2 = (p i).ε/4 by ring]
  split <;> rfl

theorem case_pt [∀ i, DecidableEq (I i)] (hc : ∀ i, 0 < c i)
    (ev : Evaluator p) (h : PT R x (fun i => (p i).sourceTape (c i)))
    (hq : PT R x (fun i => ticks (q i)))
    (hb : Bound R (fun i => 2^(p i).bits (q i))) :
    PT R x (fun i => ((p i).instanceOf (q i) (c i) (hc i)).input) := by
  have a := size_pt h.left
  have z := a.countNat
  have s := h.right.left.pair (z.tickClog.pair (Adaptive.padded_pt z))
  exact s.pair (a.pair (h.right.right.pair (scores_pt ev h.left hq hb)))

end
end IntervalSums.ReportRaw
