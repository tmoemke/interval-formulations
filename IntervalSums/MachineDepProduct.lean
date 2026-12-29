/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDepRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating dependent functions, including intermediate tables

The right fold stores the tuples on a suffix. Every nonempty full
product dominates every suffix product. A tuple has one framed field
per factor, even when the fields have different types.
-/
namespace IntervalSums.Machine.Catalog
variable {α : Type}

def joinRows (e : α → List Tape) : List α → List Tape
  | [] => [[]]
  | a :: l => ((e a) ×ˢ (joinRows e l)).map (pairKey id id)

theorem join_length (e : α → List Tape) (a : α) (l : List α) :
    (joinRows e (a::l)).length = (e a).length * (joinRows e l).length := by
  rw [joinRows,List.length_map,List.length_product]

theorem join_drop (e : α → List Tape) (l : List α) (hp : 0 < (joinRows e l).length) (k : Nat) :
    (joinRows e (l.drop k)).length ≤ (joinRows e l).length := by
  induction l generalizing k with
  | nil => simp
  | cons a l ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [join_length] at hp ⊢
      have hl := Nat.pos_of_mul_pos_right hp; have hr := Nat.pos_of_mul_pos_left hp
      exact (ih hr k).trans (Nat.le_mul_of_pos_left _ hl)

theorem join_factor (e : α → List Tape) (l : List α) (hp : 0 < (joinRows e l).length)
    (a : α) (ha : a ∈ l) : (e a).length ≤ (joinRows e l).length := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [join_length] at hp ⊢
    have hl := Nat.pos_of_mul_pos_right hp; have hr := Nat.pos_of_mul_pos_left hp
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_mul_of_pos_right _ hr
    · exact (ih hr ha).trans (Nat.le_mul_of_pos_left _ hl)

theorem join_width (e : α → List Tape) (l : List α) {w : Tape} (h : w ∈ joinRows e l) :
    w.length ≤ (table (fun i => rows (e i)) l).length := by
  induction l generalizing w with
  | nil =>
    simp [joinRows] at h
    simp [h]
  | cons a l ih =>
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hv⟩ := List.mem_product.mp hp
    have hu := entry_length id ha
    simp only [table,List.map_id,id_eq] at hu
    have := ih hv
    rw [pairKey,Frame.length_encode,table_cons,Frame.length_encode]
    simp only [id_eq]
    omega

theorem join_map {β : Type} (e : β → List Tape) (l : List α) (f : α → β) :
    joinRows e (l.map f) = joinRows (fun i => e (f i)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,joinRows,joinRows,ih]

theorem pi_eq {n : Nat} {A : Fin n → Type} (v : ∀ i, Enumeration (A i))
    (e : ∀ i, A i → Tape) :
    (Enumeration.pi v).entries.map (vec e) =
      joinRows (fun i => (v i).entries.map (e i)) (List.finRange n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,joinRows,join_map,← ih (fun i => v i.succ) (fun i => e i.succ)]
    rw [Enumeration.pi]
    change (((v 0).entries.flatMap (fun x =>
      (Enumeration.pi (fun i : Fin n => v i.succ)).entries.map (Prod.mk x))).map
      (fun p => Fin.cons p.1 p.2)).map (vec e) =
      (((v 0).entries.map (e 0)).flatMap (fun x =>
       ((Enumeration.pi (fun i : Fin n => v i.succ)).entries.map (vec (fun i => e i.succ))).map (Prod.mk x))).map (pairKey id id)
    simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,
      vec_cons,pairKey,id_eq]

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape}
    {A : (i : ι) → Fin (n i) → Type}
    {e : (i : ι) → ∀ j, A i j → Tape}
    {v : (i : ι) → ∀ j, Enumeration (A i j)}

theorem join_pt {B : ι → Type} {l : (i : ι) → List (B i)} {f : (i : ι) → B i → List Tape}
    (h : PT R x (fun i => table (fun j => rows (f i j)) (l i)))
    (hp : ∀ i, 0 < (joinRows (f i) (l i)).length)
    (hb : Bound R (fun i => (joinRows (f i) (l i)).length)) :
    PT R x (fun i => rows (joinRows (f i) (l i))) := by
  let s := fun i r => rows (joinRows (f i) r)
  apply h.foldRight s (PT.const h.input (rows [[]]))
  let idx := fun j : Back l => j.1
  have hs : Short (fun j : Back l => R j.1) (fun j => s j.1 (suffix l j)) := by
    refine ((hb.pull idx).mul ((h.suffixShort.scale 2).inc 1)).mono ?_
    intro j
    refine (rows_bound _ _ (fun _ hw => join_width _ _ hw)).trans (Nat.mul_le_mul_right _ ?_)
    simp only [suffix,List.take_reverse,List.reverse_reverse]
    exact join_drop _ _ (hp _) _
  have g := PT.id (h.reverseTable.localInput.left.output.pair hs)
  have he := g.left.eq (z := fun j => table id (f j.1 (current l j))) (fun _ => by simp [table,current])
  have hw := g.right.eq (z := fun j => table id (joinRows (f j.1) (suffix l j))) (fun _ => by simp [table,s])
  exact he.product hw

theorem pi_pt (v : (i : ι) → ∀ j, Enumeration (A i j))
    (e : (i : ι) → ∀ j, A i j → Tape)
    (h : PT R x (fun i => table (fun j => table (e i j) (v i j).entries) (List.finRange (n i))))
    (hp : ∀ i, 0 < (Enumeration.pi (v i)).entries.length)
    (hb : Bound R (fun i => (Enumeration.pi (v i)).entries.length)) :
    PT R x (fun i => table (vec (e i)) (Enumeration.pi (v i)).entries) := by
  apply PT.eq (join_pt (f := fun i j => (v i j).entries.map (e i j)) h ?_ ?_)
  · intro i
    rw [table,pi_eq]
  · intro i
    rw [← pi_eq,List.length_map]
    exact hp i
  · apply hb.mono
    intro i
    rw [← pi_eq,List.length_map]

theorem factor_le {n : Nat} {A : Fin n → Type} (v : ∀ i, Enumeration (A i))
    (hp : 0 < (Enumeration.pi v).entries.length) (j : Fin n) :
    (v j).entries.length ≤ (Enumeration.pi v).entries.length := by
  have he := congrArg List.length (pi_eq v (fun _ _ => []))
  simp only [List.length_map] at he
  rw [he] at hp ⊢
  simpa only [List.length_map] using join_factor _ _ hp j (List.mem_finRange j)

end IntervalSums.Machine.Catalog
