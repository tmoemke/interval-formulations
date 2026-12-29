/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveWalkPT
public import IntervalSums.MachineRatPTSum

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Locating cells from the tree shape alone -/
namespace IntervalSums.Adaptive
open Machine

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem Scan.emit {A : Type} {P : Scan A} {t : ι → Tree} {a : ι → A}
    (fast : P.Fast) (ht : PT R x (fun i => (t i).code))
    (ha : PT R x (fun i => P.enc (a i))) (hb : Bound R (fun i => P.size (a i)))
    (f : ι → A × Mark → Tape)
    (body : ∀ {I : Type} (ix : I → ι) {y : I → Tape} {v : I → A × Mark},
       PT (fun j => R (ix j)) y (fun j => x (ix j)) →
       PT (fun j => R (ix j)) y (fun j => P.enc (v j).1) →
       PT (fun j => R (ix j)) y (fun j => raw (v j).2) →
       PT (fun j => R (ix j)) y (fun j => f (ix j) (v j))) :
    PT R x (fun i => (P.visit (t i) (a i)).flatMap (f i)) := by
  apply Scan.run fast ht ha hb
  let l := fun i => P.visit (t i) (a i)
  let ix := fun j : StepIndex l => j.1
  have h : PT R x (fun i => table (fun v => raw v.2) (l i)) :=
    ht.eq fun i => (P.input _ _).symm
  have u : Short (fun j : StepIndex l => R j.1) (fun j => P.enc (record l j).1) :=
    (hb.pull ix).mono fun j => (P.cost _).trans (P.bounded _ _ _ (record_mem l j))
  have z := PT.id ((u.pair (row_pt h)).pair (ht.input.pull ix))
  exact body ix (v := record l) z.right z.left.left z.left.right

theorem mark_pt {m : ι → Mark} {f : ι → Mark → Tape} (h : PT R x (fun i => raw (m i)))
    (hn : PT R x (fun i => f i none))
    (hs : ∀ {I : Type} (ix : I → ι) {p q : I → ℕ},
      PT (fun j => R (ix j)) (fun j => x (ix j)) (fun j => field (p j)) →
      PT (fun j => R (ix j)) (fun j => x (ix j)) (fun j => field (q j)) →
      PT (fun j => R (ix j)) (fun j => x (ix j)) (fun j => f (ix j) (some (p j,q j)))) :
    PT R x (fun i => f i (m i)) := by
  apply (present_pt h).split
  · apply (hn.pull Subtype.val).eq
    intro i
    have e : m i.val = none := by simpa [Mark.present] using i.property
    simp [e]
  · let J := {i // (m i).present = true}
    let g := fun j : J => (m j.val).get j.property
    have he (j : J) : m j.val = some (g j) := (Option.some_get _).symm
    have h' : PT (fun j : J => R j) (fun j => x j)
        (fun j => field (g j).1 ++ field (g j).2) := by
      apply (h.pull Subtype.val).eq; intro j; rw [he]; rfl
    apply (hs Subtype.val h'.firstNat h'.afterNat).eq
    intro j
    simp only [he]

namespace Cell
def code (J : Cell) := field J.a ++ field J.b
def radius (J : Cell) := max J.a (J.b+1)
def size (J : Cell) := 4*digits J.radius+2

theorem size_code (J : Cell) : J.code.length ≤ J.size := by
  have := Dot.digits_mono (Nat.le_max_left J.a (J.b+1))
  have := Dot.digits_mono ((Nat.le_succ J.b).trans (Nat.le_max_right J.a (J.b+1)))
  simp only [size,radius,code,List.length_append,length_field]
  omega

theorem smaller (J : Cell) : J.left.size ≤ J.size ∧ J.right.size ≤ J.size := by
  have l : J.left.radius ≤ J.radius := by simp only [left,radius,mid]; omega
  have r : J.right.radius ≤ J.radius := by simp only [right,radius,mid]; omega
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (Dot.digits_mono l)) _,
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Dot.digits_mono r)) _⟩

def scan : Scan Cell where
  enc := code
  next J _ _ := (J.left,J.right)
  size := size
  cost := size_code
  down J _ _ := J.smaller

variable {J : ι → Cell}

theorem size_pt (h : PT R x (fun i => (J i).code)) : Bound R (fun i => (J i).size) := by
  have u := h.firstNat.maxNat (h.afterNat.addNat (PT.const h.input (field 1)))
  apply (u.output.scale 2).mono
  intro i
  simp only [size,radius,length_field]; omega

theorem mid_pt (h : PT R x (fun i => (J i).code)) :
    PT R x (fun i => field (J i).mid) :=
  (h.firstNat.addNat h.afterNat).divNat (PT.const h.input (field 2))

theorem left_pt (h : PT R x (fun i => (J i).code)) :
    PT R x (fun i => (J i).left.code) := h.firstNat.append (mid_pt h)

theorem right_pt (h : PT R x (fun i => (J i).code)) :
    PT R x (fun i => (J i).right.code) :=
  ((mid_pt h).addNat (PT.const h.input (field 1))).append h.afterNat

theorem fast : scan.Fast := by
  intro I r w b p q h _ _
  exact (left_pt (J := b) h).pair ((right_pt (J := b) h).pair (PT.const h.input []))

end Cell
end IntervalSums.Adaptive
