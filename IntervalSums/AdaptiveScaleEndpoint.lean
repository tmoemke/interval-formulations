/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleSparse

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage of the sparse interface

Any two reports and any permitted exact increments on a finite child
can be presented in the input format. The dense fallback uses one
difference per child position. The format also admits direct weighted
endpoint lists, as supplied by a sparse data structure.
-/
namespace IntervalSums.AdaptiveScale

variable {m n K W : ℕ}

section
variable {A : Type} [AddMonoid A] [Sub A]

def jumps (f : ℕ → A) (n : ℕ) :=
  (List.range n).map fun j => (j+1, f j-f (j+1))

omit [AddMonoid A] in
theorem jumps_length (f : ℕ → A) (n : ℕ) : (jumps f n).length = n := by simp [jumps]

private theorem at_end (f : ℕ → A) (n : ℕ) : mass (jumps f n) n = 0 := by
  have he : (jumps f n).map (fun p => if n < p.1 then p.2 else 0) =
      (jumps f n).map (fun _ => (0:A)) := by
    apply List.map_congr_left
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp hj
    exact if_neg (by dsimp; omega)
  rw [mass,he,List.map_const']
  simp

theorem telescope (f : ℕ → A) (n : ℕ)
    (h : ∀ j < n, f j - f (j+1) + f (j+1) = f j) (j : ℕ) (hj : j ≤ n) :
    mass (jumps f n) j + f n = f j := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    rw [this,at_end,zero_add]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl|hj
    · rw [at_end,zero_add]
    · have h0 := ih (fun i hi => h i (by omega)) (by omega)
      have hd : jumps f (n+1) = jumps f n ++ [(n+1,f n-f (n+1))] := by
        simp [jumps,List.range_succ]
      rw [hd,mass,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
        if_pos hj,add_assoc,h n (by omega)]
      exact h0

def pad (f : Fin n → A) (j : ℕ) := if hj : j < n then f ⟨j,hj⟩ else 0

def rowsOf (f : Fin n → A) := jumps (pad f) n

theorem rows_correct (f : Fin n → A)
    (h : ∀ j < n, pad f j - pad f (j+1) + pad f (j+1) = pad f j)
    (j : Fin n) : mass (rowsOf f) j.val = f j := by
  have ht := telescope (pad f) n h j.val j.isLt.le
  simpa [pad,rowsOf] using ht
end

theorem rows_nat (f : Fin n → ℕ) (hf : Antitone f) (j : Fin n) :
    mass (rowsOf f) j.val = f j := by
  apply rows_correct
  intro i hi
  apply Nat.sub_add_cancel
  unfold pad
  by_cases h : i+1 < n
  · rw [dif_pos h,dif_pos hi]
    exact hf (show (⟨i,hi⟩ : Fin n) ≤ ⟨i+1,h⟩ by exact Nat.le_succ i)
  · rw [dif_neg h]
    exact Nat.zero_le _

theorem rows_rat (f : Fin n → ℚ) (j : Fin n) :
    mass (rowsOf f) j.val = f j :=
  rows_correct f (fun _ _ => sub_add_cancel _ _) j

def Increment.ofReports (r : Reports n W) (d : Extra ℚ n) : Increment :=
  ⟨rowsOf r.left,rowsOf (r.right ∘ Fin.rev),rowsOf d.left,rowsOf (d.right ∘ Fin.rev)⟩

theorem Increment.ofReports_agrees (r : Reports n W) (d : Extra ℚ n) :
    (ofReports r d).agrees r d :=
  ⟨rows_nat r.left r.decreasing,
   rows_nat (r.right ∘ Fin.rev) (fun _ _ hij => r.increasing (Fin.rev_le_rev.mpr hij)),
   rows_rat d.left,rows_rat (d.right ∘ Fin.rev)⟩

variable {δ t B : ℚ}

theorem height_iff (hd : 0 < δ) (ht : 0 < t) (hB : 0 ≤ B) (a : ℕ) :
    a ≤ ⌊B/δ⌋₊ ↔ δ*t*a ≤ B*t := by
  rw [Nat.le_floor_iff (by positivity),le_div_iff₀ hd]
  rw [show δ*t*a = (a:ℚ)*δ*t by ring, mul_le_mul_iff_left₀ ht]

/-- The first height in each orientation is a complete cap test.
The empty child imposes no tests. -/
theorem fits_iff {x : Profile n} (hx : x.ordered) (hd : 0 < δ) (ht : 0 < t) (hB : 0 ≤ B)
    {a b : ℕ} (ha : ∀ i : Fin n, i.val = 0 → a = x.left i)
    (hb : ∀ i : Fin n, i.val = 0 → b = x.right i.rev) :
    Fits δ t B x ↔ n = 0 ∨ max a b ≤ ⌊B/δ⌋₊ := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun _ => Or.inl rfl,fun _ => ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩⟩
  let z : Fin n := ⟨0,by omega⟩
  have hz (i : Fin n) : z ≤ i := Nat.zero_le _
  rw [or_iff_right hn,ha z rfl,hb z rfl,max_le_iff]
  constructor
  · intro h
    exact ⟨(height_iff hd ht hB _).mpr (h.1 z),(height_iff hd ht hB _).mpr (h.2 z.rev)⟩
  · rintro ⟨hl,hr⟩
    refine ⟨fun i => (height_iff hd ht hB _).mp ((hx.1 (hz i)).trans hl),fun i => ?_⟩
    have h : i ≤ z.rev := by simpa using Fin.rev_le_rev.mpr (hz i.rev)
    exact (height_iff hd ht hB _).mp ((hx.2 h).trans hr)

end IntervalSums.AdaptiveScale
