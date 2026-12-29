/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Vector outputs on the same packet grammar

The base value is paid once, at the root. The remaining coordinates are
sums of individual meeting corrections. The penalty is a separate output
so it can be constrained by one row of the transition LP.
-/
namespace IntervalSums.Coordinates
open Prices Protocol Marks Geometry Finset Classical
noncomputable section

variable {n H m : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ)

def coordinate (m : ℕ) (d : D) (e l u : ℕ) (f : Report) :=
  (if e = H+1 then Rounding.Layout.base P d else 0) +
  ∑ k ∈ range (Full.cap m), ∑ p, bill P L w m e l (u-1) f d k p

theorem coordinate_congr (d : D) {e : ℕ} (l u : ℕ) {f g : Report} (he : Same m e f g) :
    coordinate P L w m d e l u f = coordinate P L w m d e l u g := by
  unfold coordinate
  congr 1
  refine sum_congr rfl fun k hk => sum_congr rfl fun p _ => ?_
  dsimp only [bill]
  split
  · apply local_congr
    intro i ν hν
    rw [he k (mem_range.mp hk) (by omega) p i ν hν]
  · rfl

def score (m : ℕ) (d : D) (e l u : ℕ) (b : Tag n m) :=
  coordinate P L w m d e l u (report b e)

def refScore (m : ℕ) (d : D) (T : Tree) (e _a l u : ℕ) :=
  coordinate P L w m d e l u (inspect P L w m T e l (u-1))

def cost (m : ℕ) (e l u : ℕ) (b : Tag n m) :=
  Turns.localFee P L w m e l (u-1) (Turns.memory _ b.2.2.val)

def refCost (m : ℕ) (_ : Tree) (e a l u : ℕ) :=
  Turns.localFee P L w m e l (u-1) (Turns.memory _ a)

theorem score_eq (d : D) {e a l u : ℕ} {T : Tree} {b : Tag n m}
    (ho : opens P L w b e l u) (hc : correct P L w b T e l u) (hu : 0 < u) :
    score P L w m d e l u b = refScore P L w m d T e a l u := by
  apply coordinate_congr
  intro k hk hke p i ν hν
  have h := hc k 0 ⟨hk,hke,Nat.zero_le _⟩ p i
  have h0 := (Route.packet_iff ..).mp h ν (by
    change ν ∈ Packets.pendingAt m k e 0 b.2.2.val (pick k 0 p i)
    simpa [Packets.pendingAt] using Nat.lt_succ_of_le hν)
  simp only [task,ho k hk hke,Packets.offset,Nat.add_zero,pow_zero,Nat.mod_one,
    zero_mul,Nat.sub_zero] at h0
  unfold inspect
  rw [Nat.sub_add_cancel hu]
  exact h0

theorem cost_eq {e a l u : ℕ} {T : Tree} {b : Tag n m}
    (ha : b.2.2 = Turns.memory _ a) :
    cost P L w m e l u b = refCost P L w m T e a l u := by
  have hs : Turns.memory (Full.cap m) b.2.2.val = Turns.memory _ a := by
    rw [ha]
    exact Fin.ext (Turns.suffix (by omega : Full.cap m ≤ 2*Full.cap m) _)
  unfold cost refCost
  rw [hs]

theorem root : X.occupied (H+1) = {0} := by
  ext i
  rw [mem_singleton]
  constructor
  · intro hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    exact X.root_index t
  · rintro rfl
    exact X.root_index 0 ▸ X.index_mem (H+1) 0

variable (m : ℕ)

theorem sum_score (d : D) :
    (∑ e ∈ range (H+2), ∑ j ∈ X.occupied e,
      coordinate P L w m d e (X.block e j).lo ((X.block e j).hi+1) (record P L X w m e j)) =
      (layout P L X m).value P L m w true d := by
  unfold coordinate
  simp only [sum_add_distrib,Nat.add_sub_cancel]
  rw [sum_eq_single_of_mem (H+1) (mem_range.mpr (Nat.lt_succ_self _))
    (f := fun e => ∑ _j ∈ X.occupied e, if e = H+1 then Rounding.Layout.base P d else 0)]
  · rw [root,sum_singleton,if_pos rfl]
    unfold Rounding.Layout.value Rounding.evaluation
    dsimp only
    congr 1
    simp_rw [sum_comm (t := range (Full.cap m))]
    refine sum_congr rfl fun k _ => ?_
    simp_rw [sum_comm (t := (univ : Finset (Fin 96)))]
    exact sum_congr rfl fun p _ => sum_bill P L X w m d k p
  · exact fun _ _ he => sum_eq_zero fun _ _ => if_neg he

variable {ε : ℝ} {a : ℕ → ℕ} {T : Tree}
    (hp : Tree.Permitted (Scale.digits ε) (ε/8) a n H T)
include hp

theorem fold_score (d : D) :
    T.foldWith (refScore P L w m d) (H+1) 0 0 (n+1) =
      (layout P L (Scale.decoded hp) m).value P L m w true d := by
  rw [← Scale.decoded_foldWith hp,← sum_score]
  refine sum_congr rfl fun e he => sum_congr rfl fun j hj => ?_
  have hv := Scale.decoded_subtree hp (Nat.le_of_lt_succ (mem_range.mp he)) hj
  apply coordinate_congr
  exact (checks_iff P L (Scale.decoded hp) w m hv _).mp (inspect_checks P L w m _ _ _ _)

theorem fold_cost :
    T.foldWith (refCost P L w m) (H+1) 0 0 (n+1) =
      (Scale.decoded hp).penalty P L w m := by
  rw [← Scale.decoded_foldWith hp,← Turns.sum_fee]
  simp only [refCost,Nat.add_sub_cancel]
  rw [sum_range_succ,add_eq_left]
  refine sum_eq_zero fun j _ => sum_eq_zero fun d _ => if_neg fun a => ?_
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le (L.height_le _))) a.1

end
end IntervalSums.Coordinates
