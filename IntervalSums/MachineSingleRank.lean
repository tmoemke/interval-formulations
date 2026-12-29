/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Converting preorder names into sorted mark indices -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

open Anchor.Search

theorem shift (x : Requests) (o i : ℕ) :
    x.orderAt o i = x.orderAt 0 (i-o) := by
  induction x generalizing o i with
  | empty => rfl
  | pivot u y z hy hz =>
    rw [Requests.orderAt,Requests.orderAt]
    split_ifs <;> try omega
    · rw [hy,hy (0+1)]
      congr 1
    · rw [hz,hz (0+1+y.size)]
      congr 2
      omega

def ranks : ℕ → List ℕ
  | 0 => []
  | a+1 => (perfect a).size :: ranks a ++ (ranks a).map ((perfect a).size+1 + ·)

theorem ranks_length (a : ℕ) : (ranks a).length = (perfect a).size := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp [ranks,perfect,Requests.size,ih,Nat.add_comm]

theorem rank_get (a : ℕ) (i : ℕ) (hi : i < (ranks a).length) :
    (ranks a)[i] = (perfect a).orderAt 0 i := by
  induction a generalizing i with
  | zero => simp [ranks] at hi
  | succ a ih =>
    rw [perfect,Requests.orderAt]
    cases i with
    | zero => rfl
    | succ i =>
      rw [if_pos (by omega : 0 < i+1)]
      simp only [ranks,List.cons_append,List.getElem_cons_succ]
      by_cases hl : i < (ranks a).length
      · rw [List.getElem_append_left hl,ih,if_pos (by rw [ranks_length] at hl; omega),shift _ (0+1)]
        simp

      · rw [List.getElem_append_right (not_lt.mp hl),List.getElem_map,ih,
          if_neg (by rw [ranks_length] at hl; omega),shift _ (0+1+(perfect a).size)]
        congr 2
        rw [ranks_length]
        omega

theorem ranks_bound (a z : ℕ) (haz : 2^a ≤ z) :
    (table ticks (ranks a)).length ≤ z * (2*z+1) := by
  have h : (perfect a).size ≤ z := (perfect_size a).trans_le ((Nat.sub_le _ _).trans haz)
  apply (rows_bound _ z ?_).trans
  · rw [List.length_map,ranks_length]
    exact Nat.mul_le_mul_right _ h
  · intro t ht
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ht
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hm
    rw [length_ticks,rank_get]
    exact ((perfect a).orderAt_lt (Nat.zero_le _) (by simpa [ranks_length] using hk)).le.trans h

theorem ranks_pt (ha : PT R x (fun i => ticks (a i))) (hb : Bound R (fun i => 2^a i)) :
    PT R x (fun i => table ticks (ranks (a i))) := by
  let ix := fun j : (i : ι) × Fin (a i) => j.1
  let state := fun (_ : ι) j => table ticks (ranks j)
  have short : Short (R ∘ ix) (fun j => state j.1 j.2.val) :=
    ((hb.mul ((hb.scale 2).inc 1)).pull ix).mono
      (fun j => ranks_bound _ _ (Nat.pow_le_pow_right (by decide) j.2.isLt.le))
  have z := PT.id short

  have t := z.size.eq (z := fun j => ticks (perfect j.2.val).size)
    (fun _ => congrArg ticks (ranks_length _))
  let p := fun s : StepIndex (fun j : (i : ι) × Fin (a i) => ranks j.2.val) => s.1
  have y := z.localInput
  have right := z.mapRows (B := fun _ => ℕ) (f := fun _ => ticks)
    (fun j i => (perfect j.2.val).size+1+i)
    (tick_add (y.right.comp ((succ t).pull p)) y.left)
  exact ha.iter state (PT.const ha.input []) ((t.pair (z.append right)).eq (by
    intro j
    simp only [state,ranks,List.cons_append,table_cons,table_append]))

theorem rank_pt (ha : PT R x (fun i => ticks (a i))) (hi : PT R x (fun i => ticks (j i).val))
    (hb : Bound R (fun i => 2^a i)) :
    PT R x (fun i => ticks ((perfect (a i)).orderAt 0 (j i).val)) :=
  (ranks_pt ha hb).nth (v := fun i => (perfect (a i)).orderAt 0 (j i).val) hi (by
    intro i
    rw [List.getElem?_eq_getElem (by rw [ranks_length]; exact (j i).isLt),rank_get])

end IntervalSums.Machine.Single.Names
