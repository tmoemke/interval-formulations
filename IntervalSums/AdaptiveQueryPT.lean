/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCellPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Evaluation of the four reports on the sparse code -/
namespace IntervalSums.Adaptive
open Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem sum_digits (l : List ℕ) : digits l.sum ≤ (table field l).length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.sum_cons,table_cons,Frame.length_encode,length_field]
    have w : digits (a+l.sum) ≤ digits a + digits l.sum + 1 := by
      apply digits_le (Nat.succ_pos _)
      rw [pow_succ]
      have h : a < 2^(digits a+digits l.sum) :=
        Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (digits a) _))
      have k : l.sum < 2^(digits a+digits l.sum) :=
        Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (digits l.sum) _))
      omega
    omega

theorem sum_pt {l : ι → List ℕ} (h : PT R x (fun i => table field (l i))) :
    PT R x (fun i => field (l i).sum) := by
  let s := fun i k => field ((l i).take k).sum
  have ha : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    apply ((((h.output.inc 1).scale 2).inc 1).pull (fun j : StepIndex l => j.1)).mono
    intro j
    have := sum_digits ((l j.1).take j.2.val)
    have := table_take field (l j.1) j.2.val
    simp only [s,length_field]; omega
  have z := PT.id ((row_pt h).pair ha)
  have init : PT R x (fun i => s i 0) := PT.const h.input (field 0)
  have u := h.fold s init ((z.right.addNat z.left).eq (fun j => by
    simp only [s,List.take_succ_eq_append_getElem j.2.isLt,List.sum_append,
      List.sum_singleton,record]))
  exact u.eq fun i => by simp [s]

theorem single_table {A : Type} (l : List A) (f : A → ℕ) :
    l.flatMap (fun a => Frame.encode (field (f a)) []) = table field (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,ih,List.map_cons,← List.singleton_append,table_append]
    rfl

theorem eval_pt {t : ι → Tree} {J : ι → Cell}
    (ht : PT R x (fun i => (t i).code)) (hJ : PT R x (fun i => (J i).code))
    (f : ι → Cell × Mark → ℕ)
    (body : ∀ {I : Type} (ix : I → ι) {y : I → Tape} {v : I → Cell × Mark},
       PT (fun j => R (ix j)) y (fun j => x (ix j)) →
       PT (fun j => R (ix j)) y (fun j => (v j).1.code) →
       PT (fun j => R (ix j)) y (fun j => raw (v j).2) →
       PT (fun j => R (ix j)) y (fun j => field (f (ix j) (v j)))) :
    PT R x (fun i => field (((Cell.scan.visit (t i) (J i)).map (f i)).sum)) := by
  apply sum_pt
  simp_rw [← single_table]
  apply Scan.emit (a := J) Cell.fast ht hJ (Cell.size_pt hJ)
  intro I ix y v h ha hm
  exact (body ix (v := v) h ha hm).pair (PT.const h.input [])

def cnt (d : Bool) : Mark → ℕ
  | none => 0
  | some (p,s) => if d then p else s

theorem cnt_pt {m : ι → Mark} (d : Bool) (h : PT R x (fun i => raw (m i))) :
    PT R x (fun i => field (cnt d (m i))) := by
  apply mark_pt (f := fun _ m => field (cnt d m)) h (PT.const h.input (field 0))
  intro I ix p q hp hq
  cases d
  · exact hq
  · exact hp

variable {J : ι → Cell} {t : ι → Tree} {z : ι → ℕ}

theorem Tree.mass_pt (d : Bool) (ht : PT R x (fun i => (t i).code))
    (hJ : PT R x (fun i => (J i).code)) :
    PT R x (fun i => field ((t i).mass d)) := by
  have h := eval_pt ht hJ (fun _ v => cnt d v.2) (fun _ _ _ _ _ hm => cnt_pt d hm)
  apply h.eq
  intro i
  generalize J i = K
  generalize t i = s
  congr 1
  induction s generalizing K with
  | nil => simp [Scan.visit,cnt,mass]
  | node p q l r hl hr =>
    simp only [Scan.visit,List.map_cons,List.map_append,List.sum_cons,List.sum_append,mass]
    rw [hl,hr]
    rw [Nat.add_assoc]; rfl

theorem Cell.hit_pt {k : ι → ℕ} (d u : Bool) (hJ : PT R x (fun i => (J i).code))
    (hz : PT R x (fun i => field (z i))) (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => field ((J i).hit d u (z i) (k i))) := by
  have h0 := PT.const hJ.input (field 0)
  cases d <;> cases u
  · apply ((hz.ltNat hJ.afterNat).ite h0 hk).eq
    intro i; simp [hit,test]; split_ifs <;> first | rfl | omega
  · apply ((hz.ltNat hJ.firstNat).ite h0 hk).eq
    intro i; simp [hit,test]; split_ifs <;> first | rfl | omega
  · apply ((hJ.firstNat.ltNat hz).ite h0 hk).eq
    intro i; simp [hit,test]; split_ifs <;> first | rfl | omega
  · apply ((hJ.afterNat.ltNat hz).ite h0 hk).eq
    intro i; simp [hit,test]; split_ifs <;> first | rfl | omega

theorem Tree.read_pt (d u : Bool) (ht : PT R x (fun i => (t i).code))
    (hJ : PT R x (fun i => (J i).code)) (hz : PT R x (fun i => field (z i))) :
    PT R x (fun i => field ((t i).read (J i) d u (z i))) := by
  have h := eval_pt ht hJ (fun i v => v.1.hit d u (z i) (cnt d v.2))
    (fun ix _ _ h ha hm => Cell.hit_pt d u ha (h.comp (hz.pull ix)) (cnt_pt d hm))
  apply h.eq
  intro i
  generalize J i = K
  generalize t i = s
  congr 1
  induction s generalizing K with
  | nil => simp [Scan.visit,cnt,read]
  | node p q l r hl hr =>
    simp only [Scan.visit,List.map_cons,List.map_append,List.sum_cons,List.sum_append,read, Nat.add_assoc]
    rw [hl,hr]
    rfl

theorem View.read_pt {v : ι → View} (d u : Bool) (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hz : PT R x (fun i => field (z i))) :
    PT R x (fun i => field ((v i).read (J i) d u (z i))) := by
  have ht := hv.afterNat.afterNat
  have top : PT R x (fun i => field ((v i).top d)) := by
    cases d
    · exact hv.afterNat.firstNat
    · exact hv.firstNat
  exact (top.subNat (Tree.mass_pt d ht hJ)).addNat (Tree.read_pt d u ht hJ hz)

end IntervalSums.Adaptive
