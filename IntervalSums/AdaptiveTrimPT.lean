/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveQueryPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Restriction and opening both children on tape -/
namespace IntervalSums.Adaptive
open Machine
variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem le_pt {a b : ι → ℕ} (ha : PT R x (fun i => field (a i)))
    (hb : PT R x (fun i => field (b i))) : PT R x (fun i => [decide (a i ≤ b i)]) := by
  apply ((hb.ltNat ha).ite (PT.const ha.input [false]) (PT.const ha.input [true])).eq
  intro i; by_cases h : b i < a i
  · simp [h,Nat.not_le_of_lt h]
  · simp [h,Nat.le_of_not_gt h]

theorem same_pt {a b : ι → ℕ} (ha : PT R x (fun i => field (a i)))
    (hb : PT R x (fun i => field (b i))) : PT R x (fun i => [decide (a i = b i)]) := by
  apply ((le_pt ha hb).ite (le_pt hb ha) (PT.const ha.input [false])).eq
  intro i; by_cases h : a i ≤ b i
  · simp [h, show (b i ≤ a i) ↔ a i = b i by omega]
  · simp [h, show a i ≠ b i by omega]

theorem concat_frame (a b c : Tape) : Frame.encode a b ++ c = Frame.encode a (b ++ c) := by
  induction a <;> simp_all [Frame.encode]

namespace Clip
structure Ctx where
  cell : Cell
  target : Cell
  live : Bool

def code (a : Ctx) := Frame.encode a.cell.code (Frame.encode a.target.code [a.live])
def miss (a : Ctx) := decide (a.cell.b < a.target.a ∨ a.target.b < a.cell.a)
def child (a : Ctx) (J : Cell) : Ctx := ⟨J,a.target,if miss a then false else a.live⟩
def weight (a : Ctx) := 2*a.cell.size + 2*a.target.code.length + 3
def scan : Scan Ctx where
  enc := code
  next a _ _ := (child a a.cell.left,child a a.cell.right)
  size := weight
  cost a := by
    have := a.cell.size_code
    simp only [code,weight,Frame.length_encode,List.length_cons,List.length_nil]; omega
  down a _ _ := by
    have := a.cell.smaller
    simp only [child,weight]; omega

variable {a : ι → Ctx}
theorem miss_pt (h : PT R x (fun i => code (a i))) :
    PT R x (fun i => [miss (a i)]) := by
  apply ((h.left.afterNat.ltNat h.right.left.firstNat).ite (PT.const h.input [true])
    (h.right.left.afterNat.ltNat h.left.firstNat)).eq
  intro i; by_cases e : (a i).cell.b < (a i).target.a <;> simp [miss,e]

theorem fast : scan.Fast := by
  intro I r w b p q h _ _
  change PT r w (fun i => code (b i)) at h
  have g : PT r w (fun i => [if miss (b i) then false else (b i).live]) := by
    apply ((miss_pt h).ite (PT.const h.input [false]) h.right.right).eq
    intro i; split <;> rfl
  have v := h.right.left.pair g
  exact ((Cell.left_pt h.left).pair v).pair
    (((Cell.right_pt h.left).pair v).pair (PT.const h.input []))

def print (v : Ctx × Mark) : Tape :=
  if v.1.live then
    if miss v.1 then Tree.nil.code else Frame.encode (raw v.2) []
  else []

theorem correct (t : Tree) (a : Ctx) :
    (scan.visit t a).flatMap print = if a.live then (t.trim a.target a.cell).code else [] := by
  induction t generalizing a with
  | nil => simp [Scan.visit,print,Tree.trim,raw]
  | node p q l r hl hr =>
    rw [Scan.visit,List.flatMap_cons,List.flatMap_append,hl,hr]
    cases h : a.live <;> by_cases e : a.cell.b < a.target.a ∨ a.target.b < a.cell.a <;>
      simp [scan,child,print,Tree.trim,miss,h,e,raw,concat_frame] <;> split_ifs <;> first | rfl | omega

end Clip

variable {J K : ι → Cell} {t : ι → Tree} {v : ι → View} {j : ι → ℕ}
theorem Tree.trim_pt (ht : PT R x (fun i => (t i).code))
    (hJ : PT R x (fun i => (J i).code)) (hK : PT R x (fun i => (K i).code)) :
    PT R x (fun i => ((t i).trim (K i) (J i)).code) := by
  let a := fun i => Clip.Ctx.mk (J i) (K i) true
  have ha := hJ.pair (hK.pair (PT.const hJ.input [true]))
  have hb : Bound R (fun i => Clip.scan.size (a i)) :=
    (((Cell.size_pt hJ).scale 2).add (hK.output.scale 2)).inc 3
  have z := Scan.emit (a := a) Clip.fast ht ha hb (fun _ => Clip.print)
    (by
      intro I ix y b _ hc hm
      change PT _ _ (fun j => Clip.code (b j).1) at hc
      have empty := PT.const hm.input []
      exact hc.right.right.ite ((Clip.miss_pt hc).ite (PT.const hm.input nil.code)
        (hm.pair empty)) empty)
  exact z.eq (fun i => by rw [Clip.correct]; rfl)

theorem View.cut_pt (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hK : PT R x (fun i => (K i).code)) :
    PT R x (fun i => ((v i).cut (J i) (K i)).code) :=
  (read_pt true true hv hJ hK.firstNat).append
    ((read_pt false true hv hJ hK.afterNat).append (Tree.trim_pt hv.afterNat.afterNat hJ hK))

def Batch.code (w : Batch) := field w.b ++ Frame.encode w.l.code w.r.code

theorem View.open_pt (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hK : PT R x (fun i => (K i).code))
    (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => ((v i).openAt (J i) (K i) (j i)).code) := by
  have h1 := PT.const hv.input (field 1)
  have hl := cut_pt (K := fun i => (K i).before (j i)) hv hJ (hK.firstNat.append (hj.subNat h1))
  have hr := cut_pt (K := fun i => (K i).after (j i)) hv hJ ((hj.addNat h1).append hK.afterNat)
  have he := PT.const hv.input zero.code
  have a := (read_pt true true hv hJ hj).addNat (read_pt false true hv hJ hj)
  apply (a.append (((hK.firstNat.ltNat hj).ite hl he).pair ((hj.ltNat hK.afterNat).ite hr he))).eq
  intro i
  simp only [Batch.code,openAt,decide_eq_true_eq,apply_ite code]

end IntervalSums.Adaptive
