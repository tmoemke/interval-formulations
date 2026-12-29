/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorRecords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a level of a last-event record

The comparison counts a stored event exactly when it lies strictly
after the requested start. In the reverse direction the start is the
reflection of the right endpoint in the full slot interval.
-/
namespace IntervalSums.Machine.VectorLP.Records
open CutUniform Words

theorem ticks_sum {A : Type} (l : List A) (f : A → ℕ) :
    l.flatMap (fun v => ticks (f v)) = ticks ((l.map f).sum) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,ih,List.map_cons,List.sum_cons,ticks_append]

theorem decode_eq {u h K : ℕ} (r : Record u h K) (t Q a : ℕ) (ht : t ≤ h) :
    decode r t Q a =
      min Q (((List.finRange K).map (fun q =>
        if a < (r ⟨t,Nat.lt_succ_of_le ht⟩ q).val then 1 else 0)).sum) := by
  let f := fun q : ℕ => if e : q < K then
    (if a+1 ≤ (r ⟨t,Nat.lt_succ_of_le ht⟩ ⟨q,e⟩).val then 1 else 0) else 0
  have hr : ∑ q ∈ Finset.range K, f q = ((List.range K).map f).sum := by
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [decode,dif_pos ht,hr,← List.map_coe_finRange_eq_range,List.map_map]
  apply congrArg (min Q)
  apply congrArg List.sum
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply,f,dif_pos q.isLt,Nat.add_one_le_iff]

variable {ι : Type} {R u h K t Q a : ι → ℕ} {x : ι → Tape}
    {r : (i : ι) → Record (u i) (h i) (K i)}

theorem decode_pt (hr : PT R x (fun i => name (r i)))
    (ht : PT R x (fun i => ticks (t i))) (hq : PT R x (fun i => ticks (Q i)))
    (ha : PT R x (fun i => field (a i))) (hv : ∀ i, t i ≤ h i) :
    PT R x (fun i => ticks (decode (r i) (t i) (Q i) (a i))) := by
  let v := fun i => (⟨t i,Nat.lt_succ_of_le (hv i)⟩ : Fin (h i+1))
  let l := fun i => List.finRange (K i)
  let f := fun i q => if a i < (r i (v i) q).val then 1 else 0
  let idx := fun s : StepIndex l => s.1
  unfold name fields at hr
  have row := hr.nth (v := v) ht (fun i => by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (v i).isLt),
      List.getElem_finRange]
    rfl)
  unfold rowName fields at row
  have z := row.localInput
  have k := z.left
  unfold slotName at k
  have cmp := (z.right.comp (ha.pull idx)).ltNat k
  have test := cmp.ite (PT.const z.input (ticks 1)) (PT.const z.input (ticks 0))
  have values := row.collect (fun i q => ticks (f i q)) (test.eq (by
    intro s
    simp only [idx,l,f,decide_eq_true_eq]
    split <;> rfl))
  have n := values.eq (z := fun i => ticks (((l i).map (f i)).sum))
    (fun i => ticks_sum _ _)
  have cut := (hq.countNat.minNat n.countNat).ticksNat
    (hq.count_bound.mono (fun _ => Nat.min_le_left _ _))
  exact cut.eq (fun i => by rw [decode_eq _ _ _ _ (hv i)])

variable {I : ι → Type} {qs : (i : ι) → List (I i)}
    {lev w a b : (i : ι) → I i → ℕ} {cap : ι → ℕ → ℕ}
    {s : (i : ι) → Record (u i) (h i) (K i) × Record (u i) (h i) (K i)}

theorem entry_pt (hs : PT R x (fun i => pairKey name name (s i)))
    (hu : PT R x (fun i => field (u i)))
    (hq : PT R x (fun i => table
      (Tables.query (w i) (lev i) (cap i) (a i) (b i)) (qs i)))
    (hv : ∀ i q, lev i q ≤ h i) :
    PT R x (fun i => Tables.vector (qs i)
      (entry (lev i) (cap i) (a i) (b i) (s i))) := by
  let idx := fun v : StepIndex qs => v.1
  have z := hq.localInput
  have q := z.left
  unfold Tables.query at q
  unfold pairKey at hs
  have hit := z.right.comp (hs.pull idx)
  have end' := (z.right.comp (hu.pull idx)).subNat q.right.right.right.left
  have left := decode_pt hit.left q.right.left q.right.right.right.right
    q.right.right.left (fun v => hv (idx v) _)
  have right := decode_pt hit.right q.right.left q.right.right.right.right
    end' (fun v => hv (idx v) _)
  exact hq.tabulate _ (left.pair right)

theorem table_pt (hs : PT R x (fun i => table (pairKey name name)
      (pairs (u i) (h i) (K i))))
    (hu : PT R x (fun i => field (u i)))
    (hq : PT R x (fun i => table
      (Tables.query (w i) (lev i) (cap i) (a i) (b i)) (qs i)))
    (hv : ∀ i q, lev i q ≤ h i) :
    PT R x (fun i => Tables.listBits (qs i)
      ((pairs (u i) (h i) (K i)).map (entry (lev i) (cap i) (a i) (b i)))) := by
  let l := fun i => pairs (u i) (h i) (K i)
  let idx := fun v : StepIndex l => v.1
  have z := hs.localInput
  have he := entry_pt (s := record l) z.left (z.right.comp (hu.pull idx))
    (z.right.comp (hq.pull idx)) (fun v => hv (idx v))
  exact (hs.tabulate (fun i x => Tables.vector (qs i)
    (entry (lev i) (cap i) (a i) (b i) x)) he).eq (by
      intro i
      rw [Tables.listBits,table,table,List.map_map]
      rfl)

end IntervalSums.Machine.VectorLP.Records
