/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReaderCostFrame
public import IntervalSums.GramReaderCostProbe
public import IntervalSums.GramReaderCostLoop
public import IntervalSums.GramInputReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Indexing the work by the readers used by `Grammar.program`

A literal contains two raw counts. The disjoint sums in these counts
range over pivot names and options (a path and two subsets). The charge
allows a complete scan of the summands, a quadratic scan of the marks
and a walk to the bottom of the root cell for each summand. In a joint
physical record there is a panel and a transcript. Reserve a place for
both, including in the case of absent data. This also covers restoring
two compressed answers before the panel test.
-/
namespace IntervalSums.Signed.Gram.ReaderCost
open Finset Upper Upper.NamedKey Upper.NamedKey.GridFit
  Anchor.Subdivision Comparison.Pivot.Band Enumerate Grammar TurnRead.Physical.Direct
  TurnRead.Physical.Build.Closed

set_option maxRecDepth 8192
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000

variable {n m M B H : ℕ}

def joint (n m M : ℕ) := 1 + 2 * record n m M

section Joint
variable (d : Fin (IntervalSums.Full.cap m)) (M L f : ℕ) (c : Slice.Rational.Cell)
local notation "a₀" => m-d.val/2
local notation "Column" => Origin.RawColumns d M (PhysicalHeader.mk L f c.real)

def compiled (j : Column) :=
  let p : Option (Slice.Marking (a₀) (Upper.D M d.val) L f) := j.1
  let q : Option (Slice.Row (a₀) (Upper.D M d.val) L f c.real (2^(a₀)) 0
    (Upper.U M d.val)) := j.2
  match p, q with
  | some u, some v => 1 + (panel c u + transcript c v)
  | _, _ => 1

theorem compiled_le (j : Column) (hf : f ≤ Packets.digits n) :
    compiled d M L f c j ≤ joint n m M := by
  unfold joint
  rw [two_mul]
  rcases j with ⟨_|u,_|v⟩
  all_goals try exact Nat.le_add_right 1 _
  exact Nat.add_le_add_left (Nat.add_le_add (panel_le c u (Nat.sub_le ..) hf)
    (transcript_le c v (Nat.sub_le ..) hf le_rfl (Nat.zero_le _) (distance_le d))) _

theorem restored_le (T : ℕ → ℚ) (j : Origin.SmallRaw n d M (PhysicalHeader.mk L f c.real))
    (hf : f ≤ Packets.digits n) :
    compiled d M L f c (Raw.restore T d M L f c j) ≤ joint n m M :=
  compiled_le d M L f c _ hf

end Joint

theorem physical_depth {I : Type} [Fintype I] (E : ExpandedPositions.Heights n I H)
    (h : ℕ) (T : ℕ → ℚ) (hT : ∀ i, (T i : ℝ) = E.T h i) (hn : 0 < n)
    (l u r s : ℕ) (hu : u ≤ n+1) (hs : s ≤ n+1) :
    Raw.rootDepth T l u r s ≤ Packets.digits n :=
  (Raw.rootDepth_le E h T hT hn l u r s hu hs).trans
    ((Nat.clog_mono_right 2 (Nat.le_succ (5*n))).trans (Nat.le_succ _))

def literal (n m : ℕ) :=
  64 + 2 * (Literal.countLimit n m * (2^m + 1)^2 * (Packets.digits n + 2))

def output (n m : ℕ) := Fintype.card (Tag n m) * (literal n m + 1)

/-- A single rectangular schedule for all supplemental readers. A pair
has four option tests and nine bucket tests. Each option can visit every
site. There are at most four joint records. Fee and overlap readers scan
the same sites and the shift fee has two terms at every distance. -/
def extra (n H m M : ℕ) :=
  literal n m + (4 * Literal.optionsLimit n H m + 9) + 4 * joint n m M +
    (60 * U₀ n + 8 * ((H+1)*3*IntervalSums.Full.cap m*(n+1)^4)) +
    2 * IntervalSums.Full.cap m

theorem literal_le (h : Allowance B n H m) (hB : 1024 ≤ B) :
    Within B (literal n m) 35 := by
  have hh := Literal.count_fits h.enough h.length h.marks h.subsets
  have hp := Within.add h.two (Within.one h.marks) (Within.one (show 1 ≤ B by omega))
  have hf := (digits_le h).add h.two (Within.one h.two)
  exact Within.add h.two (Within.one (show 64 ≤ B by omega))
    ((Within.one h.two).mul ((hh.mul (hp.pow 2)).mul hf))

theorem extra_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4) :
    Within B (extra n H m M) 216 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have h₄ := Within.one (show 4 ≤ B by omega)
  have h₉ := Within.one (show 9 ≤ B by omega)
  have hj := h₁.add h.two ((Within.one h.two).mul (record_le h (by omega) hM))
  have he := (literal_le h hB).add h.two ((h₄.mul h.options).add h.two h₉)
  have hp := (he.add h.two (h₄.mul hj)).add h.two h.overlap
  exact Within.raise h.two (hp.add h.two ((Within.one h.two).mul (Within.one h.cap))) (by decide)

/-- Use a complete frame and supplemental scan at every proposal or
key comparison, even for an invocation returning an empty list. This
covers the pre-filter work separately from the later visits to surviving
columns in `prepare`. -/
def proposalCount (n H m M : ℕ) :=
  1 + gate n m true + 16 * (Fintype.card (Source m) * (1 + record n m M)) +
    extra n H m M + output n m

theorem proposalCount_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4) :
    Within B (proposalCount n H m M) 450 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have hs : Within B (Fintype.card (Source m)) 2 :=
    (source_count _).trans ((Within.one (show 1000 ≤ B by omega)).mul (Within.one h.marks))
  have hr := h₁.add h.two (record_le h (by omega) hM)
  have hf := (Within.one (show 16 ≤ B by omega)).mul (hs.mul hr)
  have hg := h₁.add h.two (gate_le h (by omega) true)
  have ho := h.tag.mul ((literal_le h hB).add h.two h₁)
  exact Within.raise h.two (((hg.add h.two hf).add h.two (extra_le h hB hM)).add h.two ho)
    (by decide)

/-- Pay for a bounded prime search and hash loop on every visit.
The selected record can be inconsistent, in either branch. -/
def probeFuel (n m M : ℕ) :=
  fuel (Upper.U M (IntervalSums.Full.cap m) + Uniform.scale n m)

theorem probeFuel_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4) :
    Within B (probeFuel n m M) 140 :=
  fuel_le hB ((maxU_le h hM).add h.two (scale_le h))

section Probes
open Comparison.Pivot Comparison.Batch

theorem rowAnswer {a D d s f b k : ℕ} (j : Fin (IntervalSums.Full.cap m))
    (x : Slice.Rational.Cell) (u : Slice.Row a D d f x.real s b (Upper.U M j.val))
    (l : Budget.Name (perfect a).size (walks s b) × Comparison.Slot
      (Comparison.steps (Upper.U M j.val)))
    (q : Comparison.Probe (Comparison.steps (Upper.U M j.val))) (y : Comparison.Reply)
    (h : u.2.2.val l = some (q,y))
    (t : Comparison.Seed _ (pos_U M j.val)) (v : Comparison.Number k) :
    (answer t v q).1 = Comparison.truthful t v q ∧
      (select (Upper.U M j.val)).2 + (answer t v q).2 ≤ probeFuel n m M := by
  have hu : 1 < Upper.U M j.val := by
    have := Comparison.Pivot.Band.digits M j.val
    omega
  exact ⟨answer_eq ..,answer_ops t v q (Slice.Rational.probe_bound x u hu l q y h)
    ((distance_le j).trans (Nat.le_add_right _ _))⟩

theorem scriptAnswer {k : ℕ} (t : ShortHeader.SeedAt n m)
    (x : Uniform.Script (Uniform.scale n m) (Uniform.scale n m))
    (l : Fin (Nat.clog 2 (Uniform.scale n m+1)))
    (j : Comparison.Slot (Comparison.steps (Uniform.scale n m)))
    (q : Comparison.Probe (Comparison.steps (Uniform.scale n m))) (y : Comparison.Reply)
    (h : (x l).val j = some (q,y)) (v : Comparison.Number k) :
    (answer t v q).1 = Comparison.truthful t v q ∧
      (select (Uniform.scale n m)).2 + (answer t v q).2 ≤ probeFuel n m M :=
  ⟨answer_eq ..,answer_ops t v q (script_probe x (Uniform.scale_gt n m) l j q y h)
    (Nat.le_add_left _ _)⟩

end Probes

/-- A batch checks its gate once and can invoke a factor at every pivot. -/
def batch (m cost : ℕ) := 4 * (2^m+1) * cost

private theorem batch_le {g a cost : ℕ} (f : ℕ → ℕ)
    (ha : a ≤ m) (hg : g ≤ 4 * cost) (hf : ∀ j, f j ≤ 4 * cost) :
    g + (∑ j ∈ range (perfect a).size, f j) ≤ batch m cost := by
  have ht := sum_le_card_nsmul (range (perfect a).size) f _ (fun j _ => hf j)
  rw [card_range,smul_eq_mul] at ht
  have hp := (perfect_size a).trans_le ((Nat.sub_le ..).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha))
  exact (Nat.add_le_add hg (ht.trans (Nat.mul_le_mul_right _ hp))).trans_eq
    (by unfold batch; ring)

section Batches
open Slice Slice.Rational
variable {a D d f U s b : ℕ} {hU : 0 < U}
    (c : Cell) (v : ℕ → ℚ)

theorem rowBatch (u : Row a D d f c.real s b U) (t : Comparison.Seed U hU)
    (z : Transcript.Lists c u) (ha : a ≤ m) :
    (Scan.rowGate c u z).visits +
      (∑ j ∈ range (perfect a).size, (Scan.rowFactor c u t z j (v j)).visits)
      ≤ ReaderCost.batch m (transcript c u) :=
  batch_le _ ha (Scan.rowGate_le ..) (fun _ => Scan.rowFactor_le ..)

theorem panelBatch (u : Marking a D d f) (z : Panel.Lists u c) (ha : a ≤ m) :
    (Scan.panelGate c u z).visits +
      (∑ j ∈ range (perfect a).size, (Scan.panelFactor c u z j (v j)).visits)
      ≤ ReaderCost.batch m (panel c u) :=
  batch_le _ ha (Scan.panelGate_le ..) (fun _ => Scan.panelFactor_le ..)

end Batches

private theorem batch_within {x e : ℕ} (h : Allowance B n H m) (hx : Within B x e) :
    Within B (batch m x) (2+e) :=
  ((Within.one (le_trans (by decide : 4 ≤ 60) h.room)).mul
    (Within.one (Nat.lt_two_pow_self.trans_le h.subsets))).mul hx

def proposal (n H m M : ℕ) := batch m (proposalCount n H m M) * probeFuel n m M

theorem proposal_le (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4) :
    Within B (proposal n H m M) 592 :=
  (batch_within h (proposalCount_le h hB hM)).mul (probeFuel_le h hB hM)

section Visits
variable {J E A Z T : Type}

/-- The five alternatives are exactly those of `Grammar.tests`. -/
def visitCount (n H m M : ℕ) (main : J → ℕ) :
    Index (J ⊕ E) A Z n H (IntervalSums.Full.cap m) → ℕ
  | none => 1
  | some (.inl (.inl (.inl j))) => main j
  | some (.inl (.inl (.inr _))) => extra n H m M
  | some (.inl (.inr _)) => 1
  | some (.inr (.inl _)) => 1
  | some (.inr (.inr _)) => output n m

def ordinary (Q : FullPlan n m M T) (j : FullColumn Q) :=
  3 + gate n m false + frame (Q j.1 j.2.1) j.2.2

def compressed (Q : CodedPlan n m M T) (j : CodedColumn Q) :=
  3 + gate n m true + frame (Q j.2.2.1 j.2.2.2.1) j.2.2.2.2

variable (h : Allowance B n H m) (hB : 1024 ≤ B) (hM : Within B M 4)
include h hB hM

theorem ordinary_le (Q : FullPlan n m M T) (hs : ∀ t w, Short (Q t w))
    (j : FullColumn Q) : Within B (ordinary Q j) 156 := by
  have hg := gate_le h (by omega) false
  exact Within.add h.two ((Within.one (show 3 ≤ B by omega)).add h.two hg)
    (frame_le _ h hB hM (hs _ _) _)

theorem compressed_le (Q : CodedPlan n m M T) (hs : ∀ t w, Short (Q t w))
    (j : CodedColumn Q) : Within B (compressed Q j) 156 := by
  have hg := gate_le h (by omega) true
  exact Within.add h.two ((Within.one (show 3 ≤ B by omega)).add h.two hg)
    (frame_le _ h hB hM (hs _ _) _)

theorem visitCount_le {main : J → ℕ} (hm : ∀ j, Within B (main j) 156)
    (i : Index (J ⊕ E) A Z n H (IntervalSums.Full.cap m)) :
    Within B (visitCount n H m M main i) 216 := by
  have h₁ := Within.one (show 1 ≤ B by omega)
  have hfix := Within.raise h.two h₁ (by decide : 1 ≤ 216)
  rcases i with _|(((j|_)|_)|(_|_))
  · exact hfix
  · exact Within.raise h.two (hm j) (by decide)
  · exact extra_le h hB hM
  · exact hfix
  · exact hfix
  exact Within.raise h.two (h.tag.mul ((literal_le h hB).add h.two h₁)) (by decide)

def visits (n H m M : ℕ) (main : J → ℕ)
    (i : Index (J ⊕ E) A Z n H (IntervalSums.Full.cap m)) :=
  batch m (visitCount n H m M main i) * probeFuel n m M

theorem visits_le {main : J → ℕ} (hm : ∀ j, Within B (main j) 156)
    (i : Index (J ⊕ E) A Z n H (IntervalSums.Full.cap m)) :
    Within B (visits n H m M main i) 358 :=
  (batch_within h (visitCount_le h hB hM hm i)).mul (probeFuel_le h hB hM)

end Visits
end IntervalSums.Signed.Gram.ReaderCost
