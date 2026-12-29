/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LowerFactor
public import IntervalSums.Lift

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The padded binary instance

An unrestricted binary word contributes its bits. All addresses read
the first score argument at the right endpoint. Coordinates after the
last block are free, so every word of the requested length is accepted.
-/

namespace IntervalSums.Lower
open Finset
noncomputable section

variable {m M A n : ℕ}

def position (hn : m*A ≤ n) (ia : Fin m × Fin A) : Fin n :=
  Fin.castLE hn (finProdFinEquiv ia)

theorem position_injective (hn : m*A ≤ n) : Function.Injective (position hn) :=
  (Fin.castLE_injective hn).comp finProdFinEquiv.injective

theorem position_val (hn : m*A ≤ n) (i : Fin m) (a : Fin A) :
    (position hn (i,a)).val = i.val * A + a.val := by
  simp [position, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

def interval (hn : m*A ≤ n) {l u : ℕ} (h : l < u) (hu : u ≤ m*A) (d : ℝ) (hd : 0 < d) :
    Query n :=
  ⟨⟨l, by omega⟩,⟨u, by omega⟩,h,d,hd⟩

def query (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) : Count m M A → Query n
  | .inl i => interval hn (show i.val * A < (i.val + 1) * A by rw [Nat.succ_mul]; omega)
      (Nat.mul_le_mul_right A i.isLt) 1 zero_lt_one
  | .inr (e,p,s,t) => interval hn (cut_lt ((E e).lt p) s t) (cut_le _ _)
      (gap ((E e).src p) ((E e).dst p)) (zero_lt_one.trans_le (gap_one ((E e).lt p)))

def firstScore : Score := ⟨fun u _ => u, fun _ _ _ _ => le_max_left ..⟩

def padded (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) :
    Instance n Bool Unit (Count m M A) (Count m M A) where
  initial := fun _ => True
  final := fun _ => True
  transition := fun _ _ _ _ => True
  contribution := fun _ a => if a then 1 else 0
  nonneg := by intros; split <;> simp
  query := query E hA hn
  addr := fun j => ⟨j,(query E hA hn j).b,(query E hA hn j).lt.le,le_rfl,firstScore⟩

theorem all_accepted (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) (w : Word n Bool) :
    (padded E hA hn).Accepted w :=
  ⟨fun _ => (), trivial, trivial, fun _ => trivial⟩

abbrev Indicators (n : ℕ) := Fin n × Bool → ℝ
abbrev Output (n m M A : ℕ) := Indicators n × (Count m M A → ℝ)

def read (hn : m*A ≤ n) (x : Indicators n) : ArrayWord m A :=
  fun i a => x (position hn (i,a), true)

theorem read_binary (hn : m*A ≤ n) (w : Word n Bool) : Binary (read hn (letters w)) := by
  intro i a
  unfold read letters
  split <;> simp

theorem read_surjective (hn : m*A ≤ n) {x : ArrayWord m A} (hx : Binary x) :
    ∃ w : Word n Bool, read hn (letters w) = x := by
  classical
  let f (ia : Fin m × Fin A) := decide (x ia.1 ia.2 = 1)
  refine ⟨Function.extend (position hn) f (fun _ => false), ?_⟩
  funext i a
  simp only [read, letters, (position_injective hn).extend_apply, f]
  rcases hx i a with h|h <;> simp [h]

theorem rank_before (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) (w : Word n Bool)
    (b : Fin (n+1)) (hb : b.val ≤ m*A) :
    (padded E hA hn).rank w b = before (read hn (letters w)) b.val := by
  unfold Instance.rank
  let s := univ.image (position hn)
  have non (i : Fin n) (_ : i ∈ univ) (hi : i ∉ s) : ¬ i.val < b.val := by
    intro h
    let j : Fin (m*A) := ⟨i.val,h.trans_le hb⟩
    apply hi
    refine mem_image.mpr ⟨finProdFinEquiv.symm j,mem_univ _,?_⟩
    rw [position, Equiv.apply_symm_apply]
    rfl
  rw [← sum_subset (subset_univ s) (fun i h hi => if_neg (non i h hi))]
  unfold s
  rw [sum_image (position_injective hn).injOn, Fintype.sum_prod_type]
  simp [position_val, before, read, letters, padded]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

theorem padded_value (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) (w : Word n Bool) :
    (padded E hA hn).value w = answers E (read hn (letters w)) := by
  funext j
  change answer (query E hA hn j).scale
    ((padded E hA hn).rank w (query E hA hn j).a)
    ((padded E hA hn).rank w (query E hA hn j).b) = _
  have bound : (query E hA hn j).b.val ≤ m*A := by
    rcases j with i|⟨e,p,s,t⟩
    · exact Nat.mul_le_mul_right A i.isLt
    exact cut_le _ _
  rw [rank_before E hA hn w _ (Nat.le_trans (query E hA hn j).lt.le bound),
    rank_before E hA hn w _ bound]
  rcases j with i|⟨e,p,s,t⟩
  · exact block_count _ i
  rfl

def restrictMap (M : ℕ) (hn : m*A ≤ n) : Output n m M A →ₗ[ℝ] Point m M A where
  toFun := fun z => (read hn z.1, z.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem projected_hull (E : System m M) (hA : 0 < A) (hn : m*A ≤ n) :
    restrictMap M hn '' jointHull (padded E hA hn) = hull E A := by
  rw [jointHull, LinearMap.image_convexHull, hull]
  congr 1
  ext ⟨x,C⟩
  constructor
  · rintro ⟨_, ⟨⟨w, hw⟩,rfl⟩,e⟩
    change (read hn (letters w), (padded E hA hn).value w) = (x,C) at e
    rcases Prod.mk.inj e with ⟨rfl,rfl⟩
    exact ⟨read_binary hn w,padded_value E hA hn w⟩
  · rintro ⟨hx,hC⟩
    obtain ⟨w,hw⟩ := read_surjective hn (x := x) hx
    refine ⟨_,⟨⟨w,all_accepted E hA hn w⟩,rfl⟩,?_⟩
    change (read hn (letters w), (padded E hA hn).value w) = (x,C)
    change C = answers E x at hC
    rw [padded_value, hw, hC]

end
end IntervalSums.Lower
