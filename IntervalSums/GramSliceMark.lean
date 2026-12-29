/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSliceRoute
public import IntervalSums.PacketLabelsSubtree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous reads of rank marks

With the three slice states one can evaluate an arbitrary product
of rational functions of marks in the block containing a fixed cut.
Different marks can have different resolutions. A factor can in
particular implement a membership test or one comparison transcript.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

local notation "T" => Decor P X δ H D (TurnRead.rules k)
local notation "G" => grammar P X δ H D (TurnRead.rules k)
local notation "U" => Decorated.State n H D S (Fin (2^k))

private theorem inside_trans {V : Type} {x y z : Tree V}
    (hy : y ∈ x.subtrees) (hz : z ∈ y.subtrees) : z ∈ x.subtrees := by
  induction x with
  | leaf =>
    simp [Tree.subtrees] at hy
    subst y
    exact hz
  | unary a x ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hz
    exact List.mem_cons_of_mem _ (ih hy)
  | split a x w ih jh =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hz
    exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp hy).imp ih jh))

variable {x y : Tree (Decor P X δ H D (TurnRead.rules k))}

private theorem valid_inside (hx : (G).Accepted x) (hy : y ∈ x.subtrees) :
    (G).Valid (src y.top) y := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hy
  subst y
  exact Tree.valid_subtree hx.2 i

variable (t : Fin (n+1)) (h : ℕ) {R : RankData n H}
    (hx : (grammar P X δ H D (TurnRead.rules k)).Accepted x) (hr : ∀ i, TurnRead.rank x i = R.r i)

def Over (v : T) : Prop :=
  source h (src v) ∧ (src v).1.lo.val ≤ t.val ∧ t.val < (src v).1.hi.val+1

include hx hr in
theorem terminal_cut (hy : y ∈ x.subtrees) (ht : Over t h y.top)
    {w : Tree T} (hw : w ∈ y.subtrees) {d i : ℕ} (hd : d ≤ k) (hi : i ≤ 2^d)
    (hv : verifies id h (threshold h d i) w.top) :
    cut id h (threshold h d i) w.top = (R.block h (R.index h t)).mark (2^d) i := by
  classical
  have hw' := inside_trans hy hw
  have hc := TurnRead.canonical_mem_subtrees hx (fun i => (hr i).symm) hy
    (Option.isSome_iff_ne_none.mp ht.1.2)
  have he : (src y.top).1.level.val = h := ht.1.1
  obtain ⟨hl,hu⟩ := subtree_span (valid_inside hx hy) hw
  have hb := (Ordinary.node_rectangle (forget_valid (valid_inside hx hw'))).1
  have hi' : R.index h (src w.top).1.lo = R.index h t := by
    rw [← he]
    exact ((hc.fibre _).mpr ⟨hl, Nat.lt_succ_of_le (hb.trans hu)⟩).trans
      ((hc.fibre _).mpr ht.2).symm
  have hl' : (src w.top).2 ≠ none := by
    rcases hv.1 with h|⟨b,hb,_⟩
    · exact Option.isSome_iff_ne_none.mp h.2
    rw [hb]
    simp
  have he' : (src w.top).1.level.val ≤ h :=
    hv.1.elim (fun h => h.1.le) (fun ⟨_,_,hp⟩ => hp.1.le)
  have hm := TurnRead.canonical_mem_subtrees hx (fun i => (hr i).symm) hw' hl'
  have hu' := verified_mark id h (turn_tracks k) (valid_inside hx hw') hm
    (fun b hb => by
      rw [id,TurnRead.occupied_memory hx (Tree.count_top_of_mem_subtrees hw') hb,hr]
      rfl) hd hi hv
  rwa [← R.index_add,Nat.add_sub_of_le he',hi'] at hu'

include hx hr in
theorem terminal_at (hy : y ∈ x.subtrees) (ht : Over t h y.top)
    {d i : ℕ} (hd : d ≤ k) (hi : i ≤ 2^d) (f : ℕ → ℚ) :
    subproduct (terminal h (threshold h d i) f) y =
      f ((R.block h (R.index h t)).mark (2^d) i) := by
  refine Eq.trans ?_ (terminal_source h (threshold h d i) _ (valid_inside hx hy) ht.1)
  apply subproduct_congr
  intro w hw
  unfold terminal
  split
  · next hv => rw [terminal_cut t h hx hr hy ht hw hd hi ((markGate_iff ..).mp hv)]
  rfl

variable {J : Type} (s : Finset J) (d i : J → ℕ) (f : J → ℕ → ℚ)

def markBatch : Automaton T SliceState :=
  slice (priceAt id t h (fun _ : Fin (2^0) => 1))
    (fun v => ∏ j ∈ s, terminal h (threshold h (d j) (i j)) (f j) v)

include hx hr in
theorem markBatch_value (hh : h ≤ H+1) (hd : ∀ j ∈ s, d j ≤ k) (hi : ∀ j ∈ s, i j ≤ 2^(d j)) :
    (markBatch t h s d i f).value x =
      ∏ j ∈ s, f j ((R.block h (R.index h t)).mark (2^(d j)) (i j)) := by
  let c := ∏ j ∈ s, f j ((R.block h (R.index h t)).mark (2^(d j)) (i j))
  unfold markBatch
  rw [slice_factor _ _ _ c]
  · have hb := readAt_value id t h (fun _ : Fin (2^0) => 1) (TurnRead.carries k)
      (Nat.zero_le k) hh hx
    unfold readAt at hb
    rw [hb,one_mul]
  intro y hy hn
  have ht : Over t h y.top := by
    unfold priceAt at hn
    cases hb : y.top.val.2.1 with
    | none => simp [hb] at hn
    | some b =>
      simp only [hb] at hn
      split at hn
      · next he => exact ⟨⟨he.1,by change y.top.val.2.1.isSome; simp [hb]⟩,he.2⟩
      contradiction
  rw [subproduct_prod y s (fun j => terminal h (threshold h (d j) (i j)) (f j))]
  exact prod_congr rfl fun j hj => terminal_at t h hx hr hy ht (hd j hj) (hi j hj) (f j)

end IntervalSums.Flow.TreeGram.Automaton
