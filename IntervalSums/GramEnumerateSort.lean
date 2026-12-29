/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateOrderKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sorting candidates and rejecting duplicates

The counter records comparisons of two ordering keys. Equality is
tested first, so repeated keys require no further comparisons with
the rest of the sorted suffix. We also count visits to the end of
the list. The result agrees with sorting the corresponding finset.
-/
namespace IntervalSums.Enumerate.Flat
variable {α : Type} [Flat α]

def place (x : α) : List α → List α × ℕ
  | [] => ([x],1)
  | y :: ys =>
    if key x = key y then (y :: ys,1)
    else if key x < key y then (x :: y :: ys,2)
    else
      let z := place x ys
      (y :: z.1,z.2+2)

theorem mem_place (x y : α) (xs : List α) :
    y ∈ (place x xs).1 ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [place]
  | cons z zs ih =>
    rw [place]
    split
    · rename_i h
      rw [inj h]
      simp
    split
    · simp
    simp only [List.mem_cons,ih]
    tauto

theorem place_size (x : α) (xs : List α) :
    (place x xs).1.length ≤ xs.length + 1 ∧ (place x xs).2 ≤ 2 * xs.length + 1 := by
  induction xs with
  | nil => simp [place]
  | cons z zs ih =>
    rw [place]
    split
    · simp
    split <;> simp only [List.length_cons] <;> omega

theorem place_order (x : α) (xs : List α)
    (h : xs.Pairwise (fun i j => key i < key j)) :
    (place x xs).1.Pairwise (fun i j => key i < key j) := by
  induction xs with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · exact h
    rename_i hn
    split
    · rename_i he
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact he
      exact he.trans (hl _ hz)
    rename_i he
    refine List.pairwise_cons.mpr ⟨?_,ih hr⟩
    intro z hz
    rcases (mem_place ..).mp hz with rfl|hz
    · exact lt_of_le_of_ne (le_of_not_gt he) (Ne.symm hn)
    exact hl _ hz

def arrange : List α → List α × ℕ
  | [] => ([],0)
  | x :: xs =>
    let t := arrange xs
    let u := place x t.1
    (u.1,u.2+t.2)

theorem mem_arrange (x : α) (xs : List α) : x ∈ (arrange xs).1 ↔ x ∈ xs := by
  induction xs <;> simp [arrange,mem_place, *]

theorem arrange_size (xs : List α) :
    (arrange xs).1.length ≤ xs.length ∧ (arrange xs).2 ≤ xs.length^2 := by
  induction xs with
  | nil => simp [arrange]
  | cons x xs ih =>
    have := place_size x (arrange xs).1
    simp only [arrange,List.length_cons]
    constructor <;> nlinarith [ih.1,ih.2,this.1,this.2]

theorem arrange_order (xs : List α) :
    (arrange xs).1.Pairwise (fun i j => key i < key j) := by
  induction xs with
  | nil => simp [arrange]
  | cons x xs ih => exact place_order x _ ih

theorem arrange_eq [DecidableEq α] (xs : List α) :
    (arrange xs).1 = sort xs.toFinset := by
  letI := order α
  have hn : (arrange xs).1.Nodup :=
    (arrange_order xs).imp (fun h e => h.ne (congrArg key e))
  have hs : (arrange xs).1.Pairwise (· ≤ ·) :=
    (arrange_order xs).imp (fun h => le_of_lt h)
  have he : (arrange xs).1.toFinset = xs.toFinset := by
    ext x
    simp [mem_arrange]
  exact ((congrArg sort he.symm).trans ((List.toFinset_sort (· ≤ ·) hn).mpr hs)).symm

theorem arrange_all [Fintype α] (xs : List α) (h : ∀ x, x ∈ xs) :
    (arrange xs).1 = elements α := by
  letI := equality α
  have he : xs.toFinset = Finset.univ := by ext x; simp [h]
  rw [arrange_eq,he]
  rfl

theorem arrange_cost {n : ℕ} (xs : List α) (h : xs.length ≤ n) :
    (arrange xs).2 ≤ n^2 := (arrange_size xs).2.trans (Nat.pow_le_pow_left h 2)

theorem arrange_total {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Flat (A i)]
    (v : ∀ i, List (A i)) {n : ℕ} (hn : ∑ i, (v i).length ≤ n) :
    ∑ i, (arrange (v i)).2 ≤ n^2 := by
  rw [sq]
  have h (i) : (v i).length ≤ n :=
    (Finset.single_le_sum (f := fun i => (v i).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans hn
  refine le_trans ?_ (Nat.mul_le_mul_right n hn)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (arrange_size (v i)).2.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (h i))

end IntervalSums.Enumerate.Flat
