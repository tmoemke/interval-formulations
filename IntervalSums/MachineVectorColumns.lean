/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing a column of the vector formulation

A failure coefficient uses the supplied query prices. The remaining
rows have one coefficient per address. The score descriptions are
indexed by base arc. Neither type of coefficient uses a signed objective.
-/
namespace IntervalSums.Machine.VectorLP
open CutGraph CutLocal CutPaths Dyadic Words Words.Mass

variable {ι : Type} {R n u B : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type}
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}
    {T : (i : ι) → Tables (C i) (I i)}
    {μ : (i : ι) → I i → ℚ} {d : (i : ι) → D i}
    {e : (i : ι) → Edge (G i) (C i) (u i) (B i)}
    {j : (i : ι) → Fin (n i+1)}

section
variable {V G Y C I D A : Type} {n u B : ℕ} (p : Signed V G Y C I D A n)

def address (d : D) :=
  Frame.encode (p.key (p.Z.query d)) (Frame.encode (field (p.Z.cut d))
    (assoc p.edge (p.code d) p.gs.data))

def data := Frame.encode p.graph (Frame.encode (table p.key p.qs.data)
  (Frame.encode (ratField p.ε) (Frame.encode (slotTable n p.X.g)
    (Frame.encode (coords (raw p.key p.Z.a p.Z.b p.Z.scale) p.cs.data p.qs.data)
      (table (address p) p.ds.data)))))

def weights (μ : I → ℚ) := table (fun q => ratField (μ q)) p.qs.data

def book (T : Tables C I) := Book.data p.prepared p.ck p.key p.cs.data p.qs.data T

def estimate (T : Tables C I) (d : D) (j : Fin (n+1)) (e : Edge G C u B) :=
  Rational.estimate p.prepared T j.val e.1 e.2.2 d

def penalty [Fintype I] [Fintype C] (T : Tables C I) (μ : I → ℚ)
    (j : Fin (n+1)) (e : Edge G C u B) :=
  ∑ q, μ q * Rational.tests p.prepared T j.val e.2.1 e.2.2 q

end

theorem estimate_pt (he : Signed.evaluator p)
    (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i).val))
    (hb : PT R x (fun i => book (p i) (T i)))
    (ha : PT R x (fun i => address (p i) (d i)))
    (hedge : PT R x (fun i => Path.Counter.edgeName (p i).edge (p i).cs.data (e i))) :
    PT R x (fun i => ratField (estimate (p i) (T i) (d i) (j i) (e i))) := by
  unfold book Book.data at hb
  unfold address at ha
  unfold Path.Counter.edgeName at hedge
  have args := vectorArguments (Z := fun i => (p i).prepared) (d := d)
    (v := fun i => (e i).2.2) (T := T)
    (fun i => Signed.ordered (p i).cs) (fun i => Signed.ordered (p i).qs)
    (fun i => (p i).ck_inj) (fun i => (p i).key_inj) hl hj
    (fun i => Nat.le_of_lt_succ (j i).isLt) hb.right.right.left hb.left
    hb.right.left ha.left hedge.right.right hb.right.right.right.left hb.right.right.right.right
  have code := ha.right.right.lookup (v := fun i => (e i).1) hedge.left
    (fun i a h => (p i).edge_inj h) (fun i => (p i).gs.nodup) (fun i => (p i).gs.complete _)
  unfold Signed.evaluator at he
  have score := he.apply id d (fun i => (e i).1)
    (fun i => Rational.coordinates (p i).prepared (T i) (j i).val (e i).2.2 (d i))
    (fun _ => inCube _ _ _ _ _) code args
  apply ((hj.countNat.same ha.right.left).ite score (PT.const hj.input (ratField 0))).eq
  intro i
  simp only [beq_iff_eq,estimate,Rational.estimate,show ∀ m n, field m = field n ↔ m = n from
    fun m n => ⟨fun h => Codec.nat.injective h,fun h => congrArg field h⟩]
  change (if (j i).val = (p i).prepared.cut (d i) then _ else _) = _
  split <;> rfl

variable [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]

theorem penalty_pt (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (j i).val))
    (hb : PT R x (fun i => book (p i) (T i)))
    (hw : PT R x (fun i => weights (p i) (μ i)))
    (hedge : PT R x (fun i => Path.Counter.edgeName (p i).edge (p i).cs.data (e i))) :
    PT R x (fun i => ratField (penalty (p i) (T i) (μ i) (j i) (e i))) := by
  let qs := fun i => (p i).qs.data
  let idx := fun s : StepIndex qs => s.1
  let f := fun i q => μ i q * Rational.tests (p i).prepared (T i) (j i).val
    (e i).2.1 (e i).2.2 q
  unfold book Book.data at hb
  unfold weights at hw
  unfold Path.Counter.edgeName at hedge
  have z := hb.right.left.localInput
  have qtest := Penalty.query_pt (Z := fun s => (p (idx s)).prepared) (q := record qs)
    (fun s => Signed.ordered (p (idx s)).cs) (fun s => Signed.ordered (p (idx s)).qs)
    (fun s => (p (idx s)).ck_inj) (fun s => (p (idx s)).key_inj) (fun s => hl (idx s))
    (z.right.comp (hj.pull idx)) (fun s => Nat.le_of_lt_succ (j (idx s)).isLt)
    (z.right.comp (hb.right.right.left.pull idx)) (z.right.comp (hb.left.pull idx))
    (z.right.comp (hb.right.left.pull idx)) (z.right.comp (hedge.right.left.pull idx))
    (z.right.comp (hedge.right.right.pull idx)) (z.right.comp (hb.right.right.right.left.pull idx))
    (z.right.comp (hb.right.right.right.right.pull idx)) z.left
  have w := (z.right.comp (hw.pull idx)).indirect (v := record qs)
    (z.right.comp (hb.right.left.pull idx)) z.left
    (fun s => (p (idx s)).key_inj) (fun s => (p (idx s)).qs.complete _)
  exact (hb.right.left.sumMapRat f (w.mulRat qtest)).eq (fun i => by
    rw [Generate.order_sum (Signed.ordered (p i).qs) (f i)]
    rfl)

end IntervalSums.Machine.VectorLP
