/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTagPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Translating symbolic references to positions on tape

During a left-to-right scan the machine remembers the key, whether
it has already seen the key, and the length of the initial segment
preceding its first occurrence. A missing key yields the table length.
-/
namespace IntervalSums.Machine
namespace Address

def stat (key : Tape) (l : List Tape) :=
  Frame.encode key (Frame.encode [decide (key ∈ l)] (ticks (l.idxOf key)))

theorem start (key : Tape) : stat key [] =
    Frame.encode key (Frame.encode [false] []) := by simp [stat,ticks]

theorem next (key a : Tape) (l : List Tape) :
    stat key (l ++ [a]) =
      if decide (key ∈ l) then stat key l else
      if a == key then Frame.encode key (Frame.encode [true] (ticks (l.idxOf key)))
      else Frame.encode key (Frame.encode [false] (false :: ticks (l.idxOf key))) := by
  by_cases h : key ∈ l
  · simp [stat,List.idxOf_append,h]
  · by_cases e : a = key
    · subst a
      simp [stat,List.idxOf_append,h,List.idxOf_eq_length h]
    · have h' : key ≠ a := Ne.symm e
      have hf : (a == key) = false := by simp [e]
      simp [stat,List.idxOf_append,h,List.idxOf_eq_length h,List.idxOf_cons,hf,h',
        ticks,List.replicate_succ,Nat.add_comm]

theorem length (key : Tape) (l : List Tape) :
    (stat key l).length ≤ 2*key.length+4+l.length := by
  simp only [stat, Frame.length_encode, List.length_cons,List.length_nil,length_ticks]
  have : l.idxOf key ≤ l.length := List.idxOf_le_length
  omega

end Address

variable {ι : Type} {R : ι → Nat} {x key : ι → Tape} {l : ι → List Tape}

theorem PT.index (h : PT R x (fun i => rows (l i))) (g : PT R x key) :
    PT R x (fun i => ticks ((l i).idxOf (key i))) := by
  have ht : PT R x (fun i => table (fun t => t) (l i)) :=
    h.eq (fun i => by simp [table])
  let s := fun i k => Address.stat (key i) ((l i).take k)
  have init : PT R x (fun i => s i 0) :=
    (g.pair ((PT.const h.input [false]).pair (PT.const h.input []))).eq
      (fun i => by simp only [s,List.take_zero,Address.start])
  have hs : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    apply ((((g.output.scale 2).inc 4).add h.length.count_bound).pull
      (fun j : StepIndex l => j.1)).mono
    intro j
    apply Nat.le_trans (Address.length _ _)
    apply Nat.add_le_add_left
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have ha : Short (fun j : StepIndex l => R j.1) (fun j => record l j) :=
    ht.localInput.left.output
  have z := PT.id (ha.pair hs)
  have old := z.right
  have k := old.left
  have seen := old.right.left
  have cnt := old.right.right
  have hit := k.pair ((PT.const k.input [true]).pair cnt)
  have miss := k.pair ((PT.const k.input [false]).pair ((PT.const k.input [false]).append cnt))
  have step := seen.ite old ((z.left.same k).ite hit miss)
  have r := ht.fold s init (step.eq (fun j => by
    rw [show s j.1 (j.2.val+1) = Address.stat (key j.1)
          ((l j.1).take j.2.val ++ [record l j]) by
            simp only [s,record,List.take_succ_eq_append_getElem j.2.isLt], Address.next]
    rfl))
  exact r.right.right.eq (fun i => by rw [List.take_length])

theorem idxOf_encode {α : Type} [DecidableEq α] (e : α → Tape)
    (he : ∀ a b, e a = e b → a = b) (l : List α) (key : α) :
    (l.map e).idxOf (e key) = l.idxOf key := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.idxOf_cons,List.idxOf_cons,ih]
    by_cases h : a = key
    · simp [h]
    · have h' : e a ≠ e key := fun hh => h (he _ _ hh)
      have hf : (a == key) = false := by simp [h]
      have hg : (e a == e key) = false := by simp [h']
      rw [hf,hg]

theorem PT.address {A : ι → Type} [∀ i, DecidableEq (A i)]
    {names : (i : ι) → List (A i)} {e : (i : ι) → A i → Tape} {v : (i : ι) → A i}
    (h : PT R x (fun i => table (e i) (names i))) (g : PT R x (fun i => e i (v i)))
    (he : ∀ i a b, e i a = e i b → a = b) :
    PT R x (fun i => unary ((names i).idxOf (v i))) := by
  unfold table at h
  exact (h.index g).toUnary.eq (fun i => by rw [idxOf_encode _ (he i)])

end IntervalSums.Machine
