/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathOrder
public import IntervalSums.MachineProductPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tabulating every counter state on tape

A tuple is formed by repeatedly prepending one member of a fixed
alphabet. The alphabet contains all pairs of an exact prefix and
a list index. The partial powers never have more records than the
final power, including when there are no coordinates.
-/

namespace IntervalSums.Machine.Path.Counter
open CutGraph.Enumeration CutLocal
open Enumerate (Input)

def words (l : List Tape) : Nat → List Tape
  | 0 => [[]]
  | k+1 => (l ×ˢ words l k).map (pairKey id id)

theorem words_length (l : List Tape) (k : Nat) :
    (words l k).length = l.length^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words,List.length_map,List.length_product,ih,pow_succ']

theorem words_bound (l : List Tape) (k : Nat) {w : Tape} (h : w ∈ words l k) :
    w.length ≤ k * (2*(rows l).length+1) := by
  induction k generalizing w with
  | zero =>
    simp [words] at h
    simp [h]
  | succ k ih =>
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hb⟩ := List.mem_product.mp hp
    have hu := entry_length id ha
    simp only [table,List.map_id,id_eq] at hu
    have := ih hb
    rw [pairKey,Frame.length_encode,Nat.succ_mul k]
    simp only [id_eq]
    omega

theorem words_pt {ι : Type} {R n : ι → Nat} {x : ι → Tape} {l : ι → List Tape}
    (h : PT R x (fun i => rows (l i))) (hn : PT R x (fun i => ticks (n i)))
    (hp : ∀ i, 0 < (l i).length)
    (hb : Bound R (fun i => (l i).length ^ n i)) :
    PT R x (fun i => rows (words (l i) (n i))) := by
  let idx := fun j : (i : ι) × Fin (n i) => j.1
  let state := fun i k => Frame.encode (rows (l i)) (rows (words (l i) k))
  have hs : Short (fun j => R (idx j))
      (fun j => rows (words (l (idx j)) j.2.val)) := by
    refine ((hb.mul (((hn.count_bound.mul ((h.output.scale 2).inc 1)).scale 2).inc 1)).pull idx).mono ?_
    intro j
    refine (rows_bound _ _ (fun a ha => words_bound _ _ ha)).trans ?_
    apply Nat.mul_le_mul
    · rw [words_length]
      exact Nat.pow_le_pow_right (hp _) j.2.isLt.le
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ j.2.isLt.le)) _
  have g := PT.id (Short.pair (h.output.pull idx) hs)
  have he := g.left.eq (z := fun j => table id (l (idx j))) (fun _ => by simp [table])
  have hw := g.right.eq (z := fun j => table id (words (l (idx j)) j.2.val)) (fun _ => by simp [table])
  have step := g.left.pair (he.product hw)
  have hy := hn.iter state (h.pair (PT.const h.input (rows [[]]))) step
  exact hy.right

variable {N B : Nat} {C : Type} [DecidableEq C]

def token (v : Fin (N+1) × Fin (2^B)) := Frame.encode (field v.1.val) (ticks v.2.val)
def alphabet (N B : Nat) :=
  ((List.finRange (N+1)) ×ˢ (List.finRange (2^B))).map token

theorem alphabet_length (N B : Nat) : (alphabet N B).length = (N+1)*2^B := by
  rw [alphabet,List.length_map,List.length_product,List.length_finRange,List.length_finRange]

theorem state_names (cs : List C) (h : cs.Nodup) :
    (states N B cs).map (stateName cs) = words (alphabet N B) cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.nodup_cons] at h
    rw [List.length_cons, words,← ih h.2]
    let vals := List.finRange (N+1) ×ˢ List.finRange (2^B)
    let tail := states N B cs
    have eq (a : Fin (N+1) × Fin (2^B)) (f : State C N B) :
        stateName (c::cs) (fun i => if i = c then a else f i) =
        Frame.encode (token a) (stateName cs f) := by
      unfold stateName
      simp only [table_cons,ite_true]
      apply congrArg (Frame.encode (token a))
      unfold table
      apply congrArg rows
      apply List.map_congr_left
      intro i hi
      rw [if_neg (show i ≠ c from fun he => h.1 (he ▸ hi))]
    change (vals.flatMap (fun a => tail.map fun f i => if i = c then a else f i)).map _ =
      ((vals.map token).flatMap fun u => (tail.map (stateName cs)).map (Prod.mk u)).map _
    simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,eq]
    rfl

end IntervalSums.Machine.Path.Counter
