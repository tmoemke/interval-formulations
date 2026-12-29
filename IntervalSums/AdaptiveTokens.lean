/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveView

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Permanent inner and outer intervals for a whole batch
Endpoint witnesses from different children are paired in insertion order.
Only the proof uses the witnesses. The child recursions receive View alone.
-/
namespace IntervalSums.Adaptive
instance (J : Cell) (z : ℕ) : Decidable (J.Has z) := by unfold Cell.Has; infer_instance

abbrev Bracket := Bool → Cell
def protect (K : Cell) (j : ℕ) (p : Cell × Cell) : Bracket :=
  fun u => if u then ⟨max K.a p.1.a, min K.b p.2.b⟩
            else ⟨min j p.1.b, max j p.2.a⟩

def Brackets (I : Cell) (j : ℕ) (m : Bracket) :=
  (m false).Has j ∧ (m false).Sub I ∧ I.Sub (m true)

def covers (z : ℕ) (u : Bool) (xs : List Bracket) :=
  (xs.map (fun p => if (p u).Has z then 1 else 0)).sum

theorem cover_bounds {I : Cell} {j z : ℕ} {xs : List Bracket}
    (b : ∀ p ∈ xs, Brackets I j p) :
    covers z false xs ≤ (if I.Has z then xs.length else 0) ∧
    (if I.Has z then xs.length else 0) ≤ covers z true xs := by
  induction xs with
  | nil => simp [covers]
  | cons p xs ih =>
    obtain ⟨_,i,o⟩ := b p (by simp)
    have h := ih (fun q hq => b q (List.mem_cons_of_mem _ hq))
    simp only [covers,List.map_cons,List.sum_cons,List.length_cons] at *
    by_cases hz : I.Has z
    · simp only [if_pos hz,if_pos (hz.of_sub o)] at *
      split <;> omega
    · have hno : ¬(p false).Has z := fun a => hz (a.of_sub i)
      simp only [if_neg hz,if_neg hno] at *
      omega

variable {C h x j k T : ℕ} {J K I : Cell}

theorem protect_valid {p : Cell × Cell} (hj : I.Has j) (sub : I.Sub K)
    (l : p.1.Has I.a) (r : p.2.Has I.b) :
    Brackets I j (protect K j p) ∧ (protect K j p true).Sub K := by
  simp [protect,Brackets,Cell.Has,Cell.Sub] at *; omega

theorem covers_zip {xs ys : List Cell} (eq : xs.length = ys.length)
    (left : ∀ i ∈ xs, i.a ≤ j) (right : ∀ i ∈ ys, j ≤ i.b)
    {d : Bool} {z : ℕ} (u : Bool) (hz : Batch.Towards K j d z) :
    covers z u ((xs.zip ys).map (protect K j)) = hits d u z (if d then ys else xs) := by
  have he : (if d then ys else xs) =
      (xs.zip ys).map (if d then Prod.snd else Prod.fst) := by
    cases d
    · exact (List.map_fst_zip eq.le).symm
    · exact (List.map_snd_zip eq.ge).symm
  rw [covers,hits,he,List.map_map,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,k⟩ hmem
  obtain ⟨hl,hr⟩ := List.of_mem_zip hmem
  have al := left i hl
  have ar := right k hr
  rcases hz with ⟨⟨a,b⟩,s⟩
  cases d <;> cases u <;>
    simp [Function.comp,protect,Cell.Has,Cell.hit,Cell.test] at * <;> split_ifs <;> omega

namespace Batch
variable {w : Batch}

/-- The two states realize the very same list of intervals. This
identity holds for all cuts, regardless of which child is visited next. -/
theorem coupled (a : w.Inv C h T) (fit : J.Fits h) (s : K.Sub J)
    (hj : I.Has j) (sub : I.Sub K) (k : ℕ) :
    ∃ ms : List Bracket, ms.length = k ∧
      (∀ m ∈ ms, Brackets I j m ∧ (m true).Sub K) ∧
      ∀ d e u z, Towards K j d z →
        ((w.send J C h j I k).side d).read J e u z =
          (w.side d).read J e u z + if e=d then covers z u ms else 0 := by
  have sr := sub.trans s
  have hl : J.Has I.a := Cell.Has.of_sub ⟨le_rfl,hj.nonempty⟩ sr
  have hr : J.Has I.b := Cell.Has.of_sub ⟨hj.nonempty,le_rfl⟩ sr
  obtain ⟨xs,lx,vx,rx⟩ := View.issue_reads (a false).1 fit hl j false k
  obtain ⟨ys,ly,vy,ry⟩ := View.issue_reads (a true).1 fit hr j true k
  refine ⟨(xs.zip ys).map (protect K j),by simp [lx,ly],?_,?_⟩
  · intro m hm
    obtain ⟨⟨p,q⟩,pq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp,hq⟩ := List.of_mem_zip pq
    exact protect_valid hj sub (vx p hp) (vy q hq)
  · intro d e u z hz
    rw [side_send,covers_zip (lx.trans ly.symm) (fun i hi => (vx i hi).1.trans hj.1)
      (fun i hi => hj.2.trans (vy i hi).2) u hz]
    cases d
    · exact rx e u z hz.2
    · exact ry e u z hz.2

end Batch

/-- An uncapped physical load over the two types of ancestor contributions. -/
abbrev Load := Bool → ℕ → ℕ

namespace View

def Tracks (v : View) (J K : Cell) (f : Load) : Prop :=
  ∀ d z, K.Has z → v.read J d false z ≤ f d z ∧ f d z ≤ v.read J d true z

theorem tracks_zero (J K : Cell) : zero.Tracks J K (fun _ _ => 0) := by
  intros d z _; simp

def total (v : View) (J : Cell) (z : ℕ) := v.read J true true z + v.read J false true z

theorem guarantee {v : View} {f : Load} (g : v.Valid C h) (fit : J.Fits h)
    (a : v.Tracks J K f) (hj : K.Has j) :
    f true j + f false j ≤ v.total J j ∧
    v.total J j ≤ f true j + f false j + C*h := by
  have p := a true j hj
  have q := a false j hj
  have r := width g fit j
  unfold total; omega

end View
namespace Batch
def Tracks (w : Batch) (J K : Cell) (j : ℕ) (f : Bool → Load) : Prop :=
  ∀ d e z, Towards K j d z →
    (w.side d).read J e false z ≤ f d e z ∧ f d e z ≤ (w.side d).read J e true z

theorem open_tracks {v : View} {f : Load} (g : v.Valid C h) (fit : J.Fits h)
    (a : v.Tracks J K f) :
    (v.openAt J K j).Tracks J K j (fun _ => f) := by
  intro d e z hz
  rw [open_read g fit hz,open_read g fit hz]
  exact a e z hz.1

def addLoad (f : Bool → Load) (I : Cell) (k : ℕ) : Bool → Load :=
  fun d e z => f d e z + if e=d then (if I.Has z then k else 0) else 0

theorem tracks_send {w : Batch} {f : Bool → Load} (a : w.Inv C h T)
    (fit : J.Fits h) (s : K.Sub J) (hj : I.Has j) (sub : I.Sub K)
    (tr : w.Tracks J K j f) (k : ℕ) :
    (w.send J C h j I k).Tracks J K j (addLoad f I k) := by
  obtain ⟨ms,len,v,r⟩ := coupled a fit s hj sub k
  intro d e z hz
  have h1 := tr d e z hz
  have h2 := cover_bounds (z := z) (I := I) (j := j) (xs := ms) (fun m h => (v m h).1)
  rw [len] at h2
  rw [r d e false z hz,r d e true z hz,addLoad]
  by_cases eq : e=d <;> simp only [eq, if_true, if_false] at * <;> omega

end Batch
end IntervalSums.Adaptive
