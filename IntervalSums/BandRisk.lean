/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandOrder
public import IntervalSums.GroupRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conditional risk of a retained group

The numbers compared in a search are local to a cell. Within that cell
we need ordered pair marginals, and for each pivot we need consistency
with the probes at that pivot. We can then apply the quantile bound to
the group, still conditioning on the complete record of the joint search.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Adaptive Flow.Transcript
noncomputable section

variable {m d U a b s n k : ℕ} {hU : 0 < U} {C : Type} {x : Requests}
    {K : Finset (Fin x.size)} {t : Seed U hU} {e : Fin n ↪ Fin x.size}

/-- Only the pivots of this group require number marginals. The allowed
records still contain probes of *all* retained groups. -/
structure GroupRaw (C : Type) (x : Requests) (s b d : ℕ) (t : Seed U hU)
    (e : Fin n ↪ Fin x.size) where
  W : Flow.Table C
  zero : C
  hz : W.mass zero = 0
  single : Fin n → Number d → Budget.Entry x.size (walks s b) (steps U) → C
  pair : Fin n → Fin n → Number d → Number d → Budget.Entry x.size (walks s b) (steps U) → C
  legal : ∀ i y, Allows W (single i y) (available x s b U)
  law : ∀ i j, x.leftOf (e i) (e j) → Padding.PairLaw W (available x s b U)
    (single i) (single j) (pair i j)
  order : ∀ i j, x.leftOf (e i) (e j) → ∀ y v, ∀ r ∈ available x s b U,
    0 < W.mass (pair i j y v r) → y ≤ v
  agrees : ∀ i y, ∀ r ∈ available x s b U, 0 < W.mass (single i y r) →
    ∀ l u q v, r ((e i,l),u) = some (q,v) → v = truthful t y q

theorem available_sub : available x s b U ⊆ universeOf x.size (walks s b) U := by
  intro r hr
  classical
  obtain ⟨l,hl,h⟩ := mem_biUnion.mp hr
  exact mem_biUnion.mpr ⟨l,(mem_filter.mp hl).1,h⟩

def GroupRaw.ofRaw (s b : ℕ) (e : Fin n ↪ Fin x.size)
    (L : Raw C x (walks s b) d t) : GroupRaw C x s b d t e where
  W := L.W
  zero := L.zero
  hz := L.hz
  single i := L.single (e i)
  pair i j := L.pair (e i) (e j)
  legal i y c hc l hl q hq :=
    L.legal (e i) y c (available_sub hc) l hl q fun v => available_sub (hq v)
  law i j h :=
    ⟨fun y r hr => (L.law (e i) (e j) h).row y r (available_sub hr),
     fun y r hr => (L.law (e i) (e j) h).col y r (available_sub hr)⟩
  order i j h y v r hr := L.order (e i) (e j) h y v r (available_sub hr)
  agrees i y r hr := L.agrees (e i) y r (available_sub hr)

theorem Rule.good (r : Rule d) {B : Bins d k} (hl : r.last = k) (hc : r.cut = B.cut)
    {y : Number d} (ht : t ∉ B.bad hU y) (j : ℕ) :
    r.answer j (less t (r.threshold j) (truthful t y)) = true ↔ r.start + B.bin y ≤ j := by
  have := B.bin_le y
  unfold Rule.answer Rule.stop Rule.threshold
  rw [hc]
  split
  · exact iff_of_false (by decide) (by omega)
  split
  · exact iff_of_true rfl (by omega)
  rw [B.good ht (b := j+1-r.start) (by omega) (by omega),decide_eq_true_eq]
  omega

variable (p : Fin x.size → Rule d) (F : Scale x m a b s) (hk : K.card ≤ s)
    (L : GroupRaw C x s b d t e) (z : Replies x.size (walks s b) U)

def observed (t : Seed U hU) (F : Scale x m a b s) (hk : K.card ≤ s)
    (z : Replies x.size (walks s b) U) :=
  record ((search p t F K hk).ask (Nat.clog 2 U)) univ z

theorem permitted (t : Seed U hU) (F : Scale x m a b s) (hk : K.card ≤ s)
    (z : Replies x.size (walks s b) U) :
    observed p t F hk z ∈ Padding.family (available x s b U) :=
  (search p t F K hk).cover_sparse (thin p t F K hk) _ _ _

def weight (i : Fin n) (y : Number d) :=
  L.W.mass (Padding.pack 0 (L.single i y) L.zero (observed p t F hk z))

theorem conditional_pair {i j : Fin n} (h : x.leftOf (e i) (e j)) :
    Nonempty (Coupling (weight p F hk L z i) (weight p F hk L z j)) :=
  ⟨Padding.coupling 0 L.hz (L.law i j h) (L.order i j h) (permitted p t F hk z)⟩

theorem conditional_clip {i : Fin n} {r : Rule d} {B : Bins d k}
    (hs : e i ∈ x.kept K) (hr : p (e i) = r) (hl : r.last = k) (hc : r.cut = B.cut)
    {y : Number d} (hp : 0 < weight p F hk L z i y) (ht : t ∉ B.bad hU y) :
    let f := feed x p t z
    let w := x.spanAt 0 m f (e i)
    x.guess m f (e i) = max w.1 (min w.2 (r.start + B.bin y)) := by
  have ha := L.agrees i y _ (Padding.mem_family.mp (permitted p t F hk z))
    (Padding.positive L.hz hp).2
  apply x.guess_clip m (feed x p t z) (e i) _ (length_bound p t F hk z _ hs)
  intro l hv j
  let w := (p (e i)).threshold j
  have he (u : Slot (steps U)) :
      z ((e i,l),u) = truthful t y (script (Nat.clog 2 U) t w (fun v => z ((e i,l),v)) u) := by
    refine ha l u _ _ ?_
    have hmem : (e i,l) ∈ Budget.active (walks s b) ((search p t F K hk).lengths z) :=
      mem_filter.mpr ⟨mem_univ _,by simpa only [search,selected,if_pos hs] using hv⟩
    simp only [observed,Padding.strip,record,mem_univ,if_true,Budget.Cut.ask,if_pos hmem]
    rfl
  have heq : less t w (scriptOracle (fun v => z ((e i,l),v))) = less t w (truthful t y) :=
    (only_reads (Nat.clog 2 U) t w _ (truthful t y)
      (fun u => (he u).symm.trans (script_at (h := Nat.clog 2 U) _ (fun v => z ((e i,l),v)) u).symm)).1.symm
  change (p (e i)).answer j (less t w (scriptOracle (fun v => z ((e i,l),v)))) = true ↔ _
  rw [heq]
  unfold w
  rw [hr]
  exact r.good hl hc ht j

variable (h : Ordered x m (x.kept K) p) (r : Rule d) (B : Bins d k)
    (hs : ∀ i, e i ∈ x.kept K) (hr : ∀ i, p (e i) = r)
    (hall : ∀ j ∈ x.kept K, p j = r → ∃ i, e i = j)
    (hl : r.last = k) (hc : r.cut = B.cut)

/-- Restrict the joint search to the pivots of one rule and subtract its
offset, keeping the complete transcript in the conditional weights. -/
def clipped : Clipped B t n :=
  Clipped.of_global r.start (fun i => (x.spanAt 0 m (feed x p t z) (e i)).1)
    (fun i => (x.spanAt 0 m (feed x p t z) (e i)).2) (fun i => (e i).val)
    (fun i => x.guess m (feed x p t z) (e i)) (weight p F hk L z)
    (fun _ _ => L.W.nonneg _) (fun i => (x.span_bounds m _ (e i)).1)
    (by
      intro i
      rcases (h.group t F hk z e r hs hr hall i).2.1 with h0|⟨j,hj,ho,he⟩
      · exact Or.inl h0
      exact Or.inr ⟨j,x.ancestor_lt hj,he,conditional_pair p F hk L z ho⟩)
    (by
      intro i
      rcases (h.group t F hk z e r hs hr hall i).2.2 with h0|⟨j,hj,ho,he⟩
      · exact Or.inl (hl ▸ h0)
      exact Or.inr ⟨j,x.ancestor_lt hj,he,conditional_pair p F hk L z ho⟩)
    (fun i _ => conditional_clip p F hk L z (hs i) (hr i) hl hc)

theorem clipped_proxy {V : Number d → ℝ} (hread : r.read = V ∘ B.cut) (i : Fin n) :
    proxy x p t m z (e i) =
      V (B.cut ((clipped p F hk L z h r B hs hr hall hl hc).guess i)) := by
  have hb := (h.group t F hk z e r hs hr hall i).1.2
  have hu : x.guess m (feed x p t z) (e i) - r.start ≤ k := by omega
  unfold proxy Rule.decode
  rw [hr i,hread]
  exact congrArg (V ∘ B.cut) (min_eq_right hu).symm

variable (tables : ∀ t : Seed U hU, GroupRaw C x s b d t e)
    (w : Fin n → Number d → ℝ)

def Common : Prop := ∀ t i y, (tables t).W.mass
  ((tables t).single i y (blank _ _ _)) = w i y

theorem common (hw : Common tables w) :
    Clipped.Common (fun t z => clipped p F hk (tables t) z h r B hs hr hall hl hc) w := by
  intro t i y
  let c := search p t F K hk
  exact (Padding.total 0 (tables t).hz ((tables t).legal i y)
    (c.causal_ask (Nat.clog 2 U)) c.decreases
    (c.cover_sparse (thin p t F K hk) _)).trans (hw t i y)

include h hs hr hall hl hc in
/-- The expected charge of one group uses the actual proxy values read
by the global search, including on bad seeds. -/
theorem mean_charge {A : Type} [Fintype A] {α v : A → ℝ} {V : Number d → ℝ}
    (hread : r.read = V ∘ B.cut) (hd : d+10 ≤ U) (hn : n ≤ U)
    (hw : Common tables w) {M : ℝ} (hM : 0 ≤ M) (ht : ∀ i, ∑ y, w i y = M)
    (hq : Quantiles α v V n k B) :
    (∑ t, ∑ z : Replies x.size (walks s b) U, ∑ i, ∑ y,
      weight p F hk (tables t) z i y * mismatch α v (V y) (proxy x p t m z (e i))) ≤
      Fintype.card (Seed U hU) * (2 * M * Grid.total α) := by
  simp_rw [fun t z i => clipped_proxy p F hk (tables t) z h r B hs hr hall hl hc hread i]
  exact Clipped.mean_charge _ w hd hn
    (common p F hk h r B hs hr hall hl hc tables w hw) hM ht hq

end
end IntervalSums.Comparison.Pivot.Band
