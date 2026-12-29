/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTapes
public import IntervalSums.AdaptiveScaleMidpoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 12 along every history of adaptive choices
The induction is on the path to the state. Neither the order of visiting
the two children nor the data used to choose the next batch are fixed.
The same list of witnesses is passed to the two children of each split.
-/
namespace IntervalSums.Adaptive
open AdaptiveScale.Sweep Machine

def sideCell (K : Cell) (j : ℕ) (d : Bool) := if d then K.after j else K.before j

variable {n C T h j : ℕ} {K J : Cell} {l : List Choice} {v : View} {f : Load}

theorem side_sub (hj : K.Has j) (d : Bool) : (sideCell K j d).Sub K := by
  cases d <;> simp [sideCell,Cell.before,Cell.after,Cell.Sub,Cell.Has] at * <;> omega

theorem side_towards (hj : K.Has j) (pos : 0 < j) (d : Bool) {z : ℕ}
    (hz : (sideCell K j d).Has z) : Batch.Towards K j d z := by
  refine ⟨hz.of_sub (side_sub hj d),?_⟩
  cases d <;> simp [Cell.Has,sideCell,Cell.before,Cell.after] at * <;> omega

/-- Each list entry has exactly its specified number of permanent witnesses. -/
inductive Archive (K : Cell) (j : ℕ) : List Choice → List Bracket → Prop
  | nil : Archive K j [] []
  | cons {I : Cell} {k : ℕ} {ms ns : List Bracket} {ls : List Choice}
      (count : ms.length = k)
      (valid : ∀ m ∈ ms, Brackets I j m ∧ (m true).Sub K)
      (tail : Archive K j ls ns) : Archive K j ((I,k)::ls) (ms++ns)

theorem archive {w : Batch} (a : w.Inv C h T) (fit : J.Fits h)
    (s : K.Sub J) (ok : legal K j l) :
    ∃ ms, Archive K j l ms ∧ ∀ d e u z, Batch.Towards K j d z →
      ((run J C h j w l).side d).read J e u z =
       (w.side d).read J e u z + if e=d then covers z u ms else 0 := by
  induction l generalizing w with
  | nil => exact ⟨[],.nil,fun d e u z _ => by simp [run,covers]⟩
  | cons c l ih =>
    obtain ⟨hj,hsub⟩ := ok c List.mem_cons_self
    obtain ⟨ms,hm,valid,hm'⟩ := Batch.coupled a fit s hj hsub c.2
    obtain ⟨ns,hn,hn'⟩ := ih (Batch.send_inv a J j c.1 c.2)
      (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    refine ⟨ms++ns,.cons hm valid hn,fun d e u z hz => ?_⟩
    change ((run J C h j (w.send J C h j c.1 c.2) l).side d).read J e u z = _
    rw [hn' d e u z hz, hm' d e u z hz]
    by_cases q : e=d <;> simp [covers,q,Nat.add_assoc]

abbrev Ledger := Bool → List Bracket
def Applies (b : Ledger) (v : View) (J K : Cell) :=
  ∀ d u z, K.Has z → v.read J d u z = covers z u (b d)

def extend (b : Ledger) (ms : List Bracket) (d : Bool) : Ledger :=
  fun e => if e=d then b e ++ ms else b e

theorem inherit_both {b : Ledger} (g : v.Valid C h) (fit : J.Fits h)
    (s : K.Sub J) (hj : K.Has j) (pos : 0 < j) (ok : legal K j l)
    (bd : ∀ d, v.top d ≤ T) (prior : Applies b v J K) :
    ∃ ms, Archive K j l ms ∧ ∀ d, Applies (extend b ms d)
      ((split v J K C h j l).side d) J (sideCell K j d) := by
  obtain ⟨ms,valid,hh⟩ := archive (Batch.opened g fit hj bd) fit s ok
  refine ⟨ms,valid,fun d e u z hz => ?_⟩
  have ht := side_towards hj pos d hz
  rw [split,hh d e u z ht,Batch.open_read g fit ht,prior e u z ht.1]
  by_cases q : e=d <;> simp [extend,covers,q]

def limit (exactCap : Bool) (C n T : ℕ) :=
  if exactCap then T+C*height n else T

/-- With the second convention ('exactCap = true'), the hypothesis concerns
the physical load. In either convention it is imposed only at each pivot. -/
inductive Reach (exactCap : Bool) (C n T : ℕ) : Cell → View → Load → Prop
  | start : Reach exactCap C n T ⟨1,n⟩ View.zero (fun _ _ => 0)
  | next {J : Cell} {v : View} {f : Load} {j : ℕ} {l : List Choice}
      (path : Reach exactCap C n T J v f) (hj : J.Has j)
      (ok : legal J j l)
      (cap : (if exactCap then f true j + f false j else v.total (padded n) j) +
         introduced l j ≤ T) (d : Bool) :
      Reach exactCap C n T (sideCell J j d)
        ((split v (padded n) J C (height n) j l).side d) (new f l d)

variable {a : Bool}

theorem Reach.invariant (path : Reach a C n T K v f) :
    K.Sub ⟨1,n⟩ ∧ v.Valid C (height n) ∧ v.Tracks (padded n) K f ∧
    (∀ d, v.top d ≤ limit a C n T) ∧ ∃ b, Applies b v (padded n) K := by
  induction path with
  | start =>
    exact ⟨⟨le_rfl,le_rfl⟩,View.zero_valid _ _,View.tracks_zero _ _,fun d => by cases d <;> exact Nat.zero_le _,
      fun _ => [],fun d u z _ => by simp [covers]⟩
  | @next J v f j l _ hj ok cap d ih =>
    obtain ⟨s,g,tr,bd,b,hb⟩ := ih
    have pos := s.1.trans hj.1
    have sub := s.trans (padded_sub n)
    have fit := padded_fit n
    have c : v.total (padded n) j + introduced l j ≤ limit a C n T := by
      have := (View.guarantee g fit tr hj).2
      cases a <;> simp only [limit,if_true,Bool.false_eq_true,if_false] at * <;> omega
    obtain ⟨_,u,x,y⟩ := children g fit sub hj pos tr ok bd c
    obtain ⟨ms,_,hm⟩ := inherit_both g fit sub hj pos ok bd hb
    refine ⟨(side_sub hj d).trans s,(u d).1,?_,(u d).2,extend b ms d,hm d⟩
    cases d
    · exact x
    · exact y

theorem budget_linear (C T : ℕ) : budget C T ≤ 77*(1+T/C)*digits C := by
  have hd : 1 ≤ digits C := Nat.succ_pos _
  have h := Nat.mul_le_mul_left (T/C) hd
  unfold budget
  generalize digits C = d at *
  generalize T/C = q at *
  nlinarith

theorem Reach.reports (path : Reach a C n T K v f) (hc : 0 < C) :
    let J := padded n
    let B := limit a C n T
    v.code.length ≤ 77*(1+B/C)*digits C ∧
    (∀ d u z, v.read J d u z ≤ B) ∧ v.Tracks J K f ∧
    (∀ z, v.read J true true z + v.read J false true z ≤
      v.read J true false z + v.read J false false z + C*height n) ∧
    (∀ u x y, x ≤ y → v.read J true u y ≤ v.read J true u x ∧
      v.read J false u x ≤ v.read J false u y) ∧
    ∃ b, Applies b v J K := by
  obtain ⟨_,g,tr,bd,b⟩ := path.invariant
  exact ⟨(View.code_bound g hc bd).trans (budget_linear ..),
    fun d u z => (View.read_le g _ d u z).trans (bd d), tr,
    View.width g (padded_fit n),fun u _ _ h => v.read_mono _ u h,b⟩

end IntervalSums.Adaptive
