/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.LabelLaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deletion, order of requests and coarsening

The recovered law on a list has the right marginals on every sublist.
The positions retained may be reordered. Each position may also be
coarsened by any positive integer divisor of its resolution.
-/
namespace IntervalSums.Labels
open Finset Flow Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {q : I → ℕ} {r : J → ℕ}
    {C : Cut q → ℝ} {D : Cut r → ℝ}

/-- The linear identities on tail masses imply the corresponding
identities of expected values for arbitrary functions of the labels. -/
theorem transport (hC : Local C) (hD : Local D) (p : Label q → Label r)
    (u : Cut r → Cut q) (ht : ∀ a x, tail a (p x) = tail (u a) x)
    (hm : ∀ a, D a = C (u a)) (f : Label r → ℝ) :
    (law hC).avg (fun x => f (p x)) = (law hD).avg f := by
  apply unique (L := (law hC).map p)
  funext a
  change ((law hC).map p).avg (tail a) = (law hD).avg (tail a)
  rw [Law.map_avg, recover,hm, ← recover hC]
  exact (law hC).avg_congr fun _ _ => ht _ _

def delete (e : J ↪ I) (x : Label q) : Label (q ∘ e) := fun j => x (e j)

def insertZero (e : J ↪ I) (a : Cut (q ∘ e)) : Cut q :=
  fun i => if h : ∃ j, e j = i then
    ⟨(a h.choose).val,(a h.choose).isLt.trans_eq (congrArg (fun j => q j + 1) h.choose_spec)⟩ else 0

omit [Fintype I] in
theorem inserted (e : J ↪ I) (a : Cut (q ∘ e)) (j : J) :
    (insertZero e a (e j)).val = (a j).val := by
  have h : ∃ k, e k = e j := ⟨j,rfl⟩
  simp only [insertZero,dif_pos h]
  rw [e.injective h.choose_spec]

theorem sublist {e : J ↪ I} {D' : Cut (q ∘ e) → ℝ}
    (hC : Local C) (hD : Local D') (hm : ∀ a, D' a = C (insertZero e a))
    (f : Label (q ∘ e) → ℝ) :
    (law hC).avg (fun x => f (delete e x)) = (law hD).avg f := by
  apply transport hC hD _ (insertZero e) _ hm
  intro a x
  unfold tail
  rw [← prod_subset (subset_univ (univ.image e)) (by
    intro i _ hi
    have hn : ¬∃ j, e j = i := by simpa using hi
    simp [insertZero,hn]),prod_image e.injective.injOn]
  simp [inserted,delete]

variable {r' b : I → ℕ}

def coarsen (hb : ∀ i, 0 < b i) (he : ∀ i, q i = r' i * b i)
    (x : Label q) : Label r' :=
  fun i => ⟨(x i).val / b i,(Nat.div_lt_iff_lt_mul (hb i)).mpr ((he i) ▸ (x i).isLt)⟩

def expand (he : ∀ i, q i = r' i * b i) (a : Cut r') : Cut q :=
  fun i => ⟨(a i).val * b i, Nat.lt_succ_of_le ((Nat.mul_le_mul_right _
    (Nat.le_of_lt_succ (a i).isLt)).trans_eq (he i).symm)⟩

theorem coarser {D' : Cut r' → ℝ} (hb : ∀ i, 0 < b i) (he : ∀ i, q i = r' i * b i)
    (hC : Local C) (hD : Local D') (hm : ∀ a, D' a = C (expand he a))
    (f : Label r' → ℝ) :
    (law hC).avg (fun x => f (coarsen hb he x)) = (law hD).avg f := by
  apply transport hC hD _ (expand he) _ hm
  intro a x
  apply prod_congr rfl
  intro i _
  simp [expand,coarsen,Nat.le_div_iff_mul_le (hb i)]

/-- The expected absolute difference between two prefix lengths uses
only the individual pair mismatch probabilities. -/
def test (j n : ℕ) : ℝ := if j < n then 1 else 0

theorem tests (x q : ℕ) (hx : x ≤ q) :
    ∑ j ∈ range q, test j x = x := by
  simp only [test,← sum_filter]
  rw [show (range q).filter (fun j => j < x) = range x by
    ext i; simp only [mem_filter,mem_range]; omega]
  simp

theorem mismatch {x y q : ℕ} (hx : x ≤ q) (hy : y ≤ q) :
    |(x:ℝ) - y| = ∑ j ∈ range q, |test j x - test j y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm]
    exact (this hy hx (by omega)).trans (sum_congr rfl fun _ _ => abs_sub_comm ..)
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub,
    ← tests _ _ hy, ← tests _ _ hx, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by
    rw [abs_sub_comm,abs_of_nonneg]
    unfold test
    split_ifs <;> first | norm_num; done | omega

theorem mean_mismatch {X : Type} (L : Law X) (x y : X → ℕ) (k : ℕ)
    (hx : ∀ i, x i ≤ k) (hy : ∀ i, y i ≤ k) :
    L.avg (fun z => |(x z : ℝ) - y z|) =
      ∑ j ∈ range k, L.avg (fun z => |test j (x z) - test j (y z)|) := by
  simp only [Law.avg,fun z => mismatch (hx z) (hy z),mul_sum]
  exact sum_comm

end
end IntervalSums.Labels
