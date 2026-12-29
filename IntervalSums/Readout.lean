/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Records
public import IntervalSums.BlockFoldOrdinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scoring a derivation by reading its subtrees

The only global reference in the formula for a block is the suffix of
turns, which can be updated top down. A correct packet may give arbitrary
answers beyond the final mark. In particular it need not store the rest
of the infinite stream used in the definition of the canonical table.
-/
namespace IntervalSums.Prices
open Geometry Marks Finset Classical Packets
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

omit [Fintype D] in
theorem local_congr (l r h k q : ℕ) (p : Fin 96) (d : D)
    (t t' : Tests) (he : ∀ i, ∀ ν ≤ q, t i ν ↔ t' i ν) :
    localValue P L l r h k q p d t = localValue P L l r h k q p d t' := by
  have hr : estimate h k q p t = estimate h k q p t' := by
    funext i
    unfold estimate
    congr 2
    exact sum_congr rfl fun ν hν => if_congr (he i _ (by have := mem_range.mp hν; omega)) rfl rfl
  have hp : passes P l r k q p d t ↔ passes P l r k q p d t' := by
    simp only [passes,he _ 0 (Nat.zero_le q),he _ q le_rfl]
  unfold localValue
  rw [hr,hp]

def Same (m e : ℕ) (f g : Report) :=
  ∀ k < Full.cap m, k ≤ e → ∀ p i, ∀ ν ≤ Full.resolution m k, f k p i ν = g k p i ν

theorem charge_congr {f g : Report} {e : ℕ} (l r : ℕ) (a : Fin (2^Full.cap m))
    (he : Same m e f g) : charge P L w m e l r f a = charge P L w m e l r g a := by
  unfold charge income
  congr 1
  refine sum_congr rfl fun d _ => congrArg (w d * ·) (sum_congr rfl fun k hk =>
    sum_congr rfl fun p _ => ?_)
  dsimp only [bill]
  split
  · apply local_congr
    intro i ν hν
    rw [he k (mem_range.mp hk) (by omega) p i ν hν]
  · rfl

def Checks (T : Tree) (e l r : ℕ) (f : Report) : Prop :=
  ∀ k < Full.cap m, k ≤ e → ∀ p i,
    Route.packet (Route.threshold (e-k) (m-k/2) (pick k 0 p i))
      (fun _ => readCell P (weight P L w (e-k)) (resolution m k) l r) (f k p i) T
      (k+(m-k/2)) e l (r+1) 0 (range (Full.resolution m k+1))

def inspect (T : Tree) (e l r : ℕ) : Report := fun k p i ν =>
  readCell P (weight P L w (e-k)) (resolution m k) l r
    (T.locate (k+(m-k/2)) e l (r+1) 0 (Route.threshold (e-k) (m-k/2) (pick k 0 p i) ν))

theorem inspect_checks (T : Tree) (e l r : ℕ) : Checks P L w m T e l r (inspect P L w m T e l r) :=
  fun _ _ _ _ _ => (Route.packet_iff ..).mpr (fun _ _ => rfl)

theorem checks_iff {e j : ℕ} {T : Tree}
    (hv : Tree.Valid (X.block e j).rank T e (X.block e j).lo ((X.block e j).hi+1)
      (X.block e j).origin) (f : Report) :
    Checks P L w m T e (X.block e j).lo (X.block e j).hi f ↔
      Same m e f (record P L X w m e j) := by
  unfold Checks Same
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun hk =>
    forall_congr' fun p => forall_congr' fun i => ?_
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold record
  rw [Nat.add_sub_cancel]
  exact scan_iff P X _ m hv p i _

def treePrice (T : Tree) (e a l u : ℕ) :=
  charge P L w m e l (u-1) (inspect P L w m T e l (u-1)) (Turns.memory _ a)

theorem packet_price {e j : ℕ} {T : Tree}
    (hv : Tree.Valid (X.block e j).rank T e (X.block e j).lo ((X.block e j).hi+1)
      (X.block e j).origin) (f : Report) (hc : Checks P L w m T e (X.block e j).lo
      (X.block e j).hi f) :
    charge P L w m e (X.block e j).lo (X.block e j).hi f (Turns.memory _ j) =
      value P L X w m e j :=
  charge_congr P L w m _ _ _ ((checks_iff P L X w m hv f).mp hc)

theorem packed_price (e j : ℕ) :
    let a := (Turns.memory (2 * Full.cap m) j).val
    ∃ c : Contents m, Stores e a c (allRecords P L X w m e j) ∧
      charge P L w m e (X.block e j).lo (X.block e j).hi
        (fun k => read e a c k 0) (Turns.memory _ a) = value P L X w m e j := by
  intro a
  obtain ⟨c,hc⟩ := pack_records P L X w m e j
  refine ⟨c,hc,?_⟩
  have ha : Turns.memory (Full.cap m) a = Turns.memory _ j :=
    Fin.ext (Turns.suffix (by omega : Full.cap m ≤ 2*Full.cap m) _)
  rw [ha]
  refine charge_congr P L w m _ _ _ fun k hk _ p i ν hν => ?_
  simpa only [allRecords,Nat.add_zero,pow_zero,Nat.div_one] using zero_depth hc k hk p i ν hν

theorem tree_balance {ε : ℝ} {a : ℕ → ℕ} {T : Tree}
    (hp : Tree.Permitted (Scale.digits ε) (ε/8) a n H T)
    (c : Fin n → A → ℝ) (x : Word n A) :
    Optimization.penalized P w c L m x (Scale.decoded hp) =
      (∑ i, c i (x i)) + (∑ d, w d * Rounding.Layout.base P d) +
        T.foldWith (treePrice P L w m) (H+1) 0 0 (n+1) := by
  rw [balance,← Scale.decoded_foldWith hp]
  refine congrArg ((∑ i, c i (x i)) + (∑ d, w d * Rounding.Layout.base P d) + ·) ?_
  refine sum_congr rfl fun e he => sum_congr rfl fun j hj => ?_
  exact (packet_price P L (Scale.decoded hp) w m (Scale.decoded_subtree hp
    (Nat.le_of_lt_succ (mem_range.mp he)) hj) _ (inspect_checks P L w m _ _ _ _)).symm

end
end IntervalSums.Prices
