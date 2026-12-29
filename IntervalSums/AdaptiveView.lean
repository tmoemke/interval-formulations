/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveInsert

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Two child states, updated by one decision
For each insertion we produce one list of inner and outer endpoint pairs.
The list is a logical witness, never an input or a state field. -/
namespace IntervalSums.Adaptive
namespace View

def add (v : View) (J : Cell) (C h : ℕ) (d : Bool) (x k : ℕ) : View :=
  ⟨Tree.push C d x h v.tree J k,v.pre + if d then k else 0,
    v.suf + if d then 0 else k⟩

def issue (v : View) (J : Cell) (C h j : ℕ) (d : Bool) (x k : ℕ) : View :=
  if x = j then v else v.add J C h d x k

variable {C h x : ℕ} {v : View} {J : Cell}

@[simp] theorem add_top (v : View) (J : Cell) (C h : ℕ) (d e : Bool) (x k : ℕ) :
    (v.add J C h d x k).top e = v.top e + if e=d then k else 0 := by
  cases d <;> cases e <;> simp [add,top]

theorem issue_top (v : View) (J : Cell) (C h j : ℕ) (d e : Bool) (x k : ℕ) :
    (v.issue J C h j d x k).top e ≤ v.top e + if e=d then k else 0 := by
  unfold issue; split <;> simp

theorem issue_valid (g : v.Valid C h) (J : Cell) (j : ℕ) (d : Bool) (x k : ℕ) :
    (v.issue J C h j d x k).Valid C h := by
  unfold issue; split
  · exact g
  refine ⟨Tree.push_good g.1 J d x k, fun e => ?_⟩
  rw [add_top]
  change (Tree.push C d x h v.tree J k).mass e ≤ _
  rw [Tree.push_mass g.1]
  exact Nat.add_le_add_right (g.2 e) _

/-- An endpoint equal to the pivot gives no state update. Its singleton
cell contributes zero at every position in the corresponding strict child. -/
theorem issue_reads (g : v.Valid C h) (fit : J.Fits h) (hx : J.Has x)
    (j : ℕ) (d : Bool) (k : ℕ) :
    ∃ xs : List Cell, xs.length = k ∧ (∀ I ∈ xs, I.Has x) ∧
    ∀ e u z, (if d then j < z else z < j) →
    (v.issue J C h j d x k).read J e u z =
      v.read J e u z + if e=d then hits d u z xs else 0 := by
  by_cases eq : x = j
  · simp only [issue, if_pos eq]
    subst x
    refine ⟨List.replicate k ⟨j,j⟩,by simp,fun I hi => ?_,fun e u z hz => ?_⟩
    · rw [(List.mem_replicate.mp hi).2]; exact ⟨le_rfl, le_rfl⟩
    cases d <;> simp [Cell.hit,Cell.test] at * <;> omega
  · simp only [issue, if_neg eq]
    obtain ⟨xs,len,val,r⟩ := Tree.push_reads g.1 fit hx d k
    refine ⟨xs,len,val,fun e u z _ => ?_⟩
    rw [read,add_top]
    change _ - (Tree.push C d x h v.tree J k).mass e +
      (Tree.push C d x h v.tree J k).read J e u z = _
    rw [r, Tree.push_mass g.1, read]
    omega
end View

structure Batch where
  l : View
  r : View
  b : ℕ
deriving DecidableEq, Repr

namespace Cell
def before (K : Cell) (j : ℕ) : Cell := ⟨K.a,j-1⟩
def after (K : Cell) (j : ℕ) : Cell := ⟨j+1,K.b⟩
def tip (I : Cell) (d : Bool) := if d then I.b else I.a
end Cell

def View.openAt (v : View) (J K : Cell) (j : ℕ) : Batch :=
  ⟨if K.a < j then v.cut J (K.before j) else .zero,
   if j < K.b then v.cut J (K.after j) else .zero,
   v.read J true true j + v.read J false true j⟩

namespace Batch
def side (w : Batch) (d : Bool) : View := if d then w.r else w.l
def send (w : Batch) (J : Cell) (C h j : ℕ) (I : Cell) (k : ℕ) : Batch :=
  ⟨w.l.issue J C h j false I.a k,w.r.issue J C h j true I.b k,w.b+k⟩
def Inv (w : Batch) (C h T : ℕ) :=
  ∀ d, (w.side d).Valid C h ∧ (w.side d).top d ≤ w.b ∧
    (w.side d).top (!d) ≤ T

variable {C h T j : ℕ} {J K : Cell} {v : View} {w : Batch}

@[simp] theorem side_send (w : Batch) (J : Cell) (C h j : ℕ) (I : Cell) (k : ℕ) (d : Bool) :
    (w.send J C h j I k).side d = (w.side d).issue J C h j d (I.tip d) k := by
  cases d <;> rfl

theorem opened (g : v.Valid C h) (fit : J.Fits h) (_hj : K.Has j)
    (bounded : ∀ d, v.top d ≤ T) : (v.openAt J K j).Inv C h T := by
  have cap (d : Bool) (x : ℕ) := (View.read_le g J d true x).trans (bounded d)
  intro d
  cases d
  · simp only [View.openAt,side,Bool.false_eq_true,if_false,Bool.not_false]
    split
    next hx =>
      refine ⟨View.cut_valid g fit (show (K.before j).a ≤ (K.before j).b by
        simp [Cell.before];omega), ?_, ?_⟩
      · rw [View.cut_top]
        have := (v.read_mono J true (Nat.sub_le j 1)).2
        simp only [Cell.edge,Cell.before,Bool.false_eq_true,if_false]; omega
      · rw [View.cut_top]; exact cap _ _
    · exact ⟨View.zero_valid _ _,Nat.zero_le _,Nat.zero_le _⟩
  · simp only [View.openAt,side,if_true,Bool.not_true]
    split
    next hx =>
      refine ⟨View.cut_valid g fit (show (K.after j).a ≤ (K.after j).b from hx), ?_, ?_⟩
      · rw [View.cut_top]
        have t : v.read J true true (j+1) ≤ v.read J true true j := (v.read_mono J true (Nat.le_succ j)).1
        simp only [Cell.edge,Cell.after,if_true]; omega
      · rw [View.cut_top]; exact cap _ _
    · exact ⟨View.zero_valid _ _,Nat.zero_le _,Nat.zero_le _⟩

theorem send_inv (a : w.Inv C h T) (J : Cell) (j : ℕ) (I : Cell) (k : ℕ) :
    (w.send J C h j I k).Inv C h T := by
  intro d
  obtain ⟨g,b,t⟩ := a d
  rw [side_send]
  refine ⟨View.issue_valid g _ _ _ _ _,?_,?_⟩
  · apply (View.issue_top ..).trans
    simp [send,b]
  · apply (View.issue_top ..).trans
    cases d <;> simpa using t

theorem bounds (a : w.Inv C h T) (b : w.b ≤ T) (d e : Bool) : (w.side d).top e ≤ T := by
  obtain ⟨_,u,f⟩ := a d
  by_cases q : e=d
  · exact q ▸ (u.trans b)
  · have eq : e = !d := by cases e <;> cases d <;> simp_all
    rw [eq]; exact f

def Towards (K : Cell) (j : ℕ) (d : Bool) (z : ℕ) :=
  K.Has z ∧ (if d then j < z else z < j)

theorem open_read (g : v.Valid C h) (fit : J.Fits h) {d : Bool} {z : ℕ}
    (hz : Towards K j d z) (e u : Bool) :
    ((v.openAt J K j).side d).read J e u z = v.read J e u z := by
  rcases hz with ⟨⟨a,b⟩,h⟩
  cases d
  · simp only [Bool.false_eq_true,if_false] at h
    simp only [View.openAt,side,Bool.false_eq_true,if_false,if_pos (show K.a < j by omega)]
    exact View.cut_read g fit (show (K.before j).Has z from ⟨a,by simp [Cell.before];omega⟩) _ _
  · simp only [if_true] at h
    simp only [View.openAt,side,if_true,if_pos (show j < K.b by omega)]
    exact View.cut_read g fit (show (K.after j).Has z from ⟨h,b⟩) _ _

end Batch
end IntervalSums.Adaptive
