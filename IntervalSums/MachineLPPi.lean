/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPProducts
public import IntervalSums.MachineCatalogRows
public import IntervalSums.MachineScaleAll

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Dependent products indexed by an input enumeration

The right-to-left product routine requires a nonempty output to bound
intermediate suffix products. First test the factors for emptiness,
returning the empty table immediately when any factor is empty.
-/
namespace IntervalSums.Machine
open Catalog
open Enumerate (Input)

namespace Factor
variable {J : Type} {Q : J → Type}

noncomputable def index (l : Input J) : Fin l.data.length ≃ J :=
  Equiv.ofBijective l.data.get ⟨List.nodup_iff_injective_get.mp l.nodup,
    fun j => List.mem_iff_get.mp (l.complete j)⟩

theorem ordered (l : Input J) : (List.finRange l.data.length).map (index l) = l.data := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_finRange]
  rfl

noncomputable def order (l : Input J) (q : ∀ j, Input (Q j)) : Input (∀ j, Q j) :=
  LPPT.order ((Enumeration.pi (fun i => (q (index l i)).read)).map _
    (Equiv.piCongrLeft Q (index l)).bijective)

def key (l : Input J) (g : ∀ j, Q j → Tape) (v : ∀ j, Q j) :=
  table (fun j => g j (v j)) l.data

theorem key_inj (l : Input J) {g : ∀ j, Q j → Tape}
    (h : ∀ j, Function.Injective (g j)) : Function.Injective (key l g) := by
  intro u v he
  have hh := Words.Lists.Input.rows_injective he
  funext j
  apply h
  exact List.map_inj_left.mp hh j (l.complete j)

theorem order_eq (l : Input J) (q : ∀ j, Input (Q j)) (g : ∀ j, Q j → Tape) :
    (order l q).data.map (key l g) =
      joinRows (fun j => (q j).data.map (g j)) l.data := by
  conv_rhs => rw [← ordered l,join_map]
  refine Eq.trans ?_ (pi_eq (fun i => (q (index l i)).read) (fun i => g (index l i)))
  simp only [order,LPPT.order,Enumeration.map,List.map_map]
  apply List.map_congr_left
  intro v _
  rw [Function.comp_apply,key]
  conv_lhs => arg 2; rw [← ordered l]
  simp only [vec,table,List.map_map,Function.comp_def,Equiv.piCongrLeft_apply_apply]

theorem join_pos (f : J → List Tape) (l : List J) :
    0 < (joinRows f l).length ↔ ∀ j ∈ l, 0 < (f j).length := by
  induction l with
  | nil => simp [joinRows]
  | cons j l ih => simp [join_length,Nat.pos_iff_ne_zero,ih]

theorem rows_empty (l : List Tape) : rows l = [] ↔ l = [] := by
  constructor
  · intro h
    have := rows_length l
    rw [h] at this
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero this)
  rintro rfl
  rfl

end Factor

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}
    {J : ι → Type} {l : (i : ι) → Input (J i)}
    {Q : (i : ι) → J i → Type} {q : (i : ι) → ∀ j, Input (Q i j)}
    {g : (i : ι) → ∀ j, Q i j → Tape}

theorem PT.joinRowsTotal {v : (i : ι) → List (J i)} {f : (i : ι) → J i → List Tape}
    (h : PT R x (fun i => table (fun j => rows (f i j)) (v i)))
    (hb : Bound R (fun i => (joinRows (f i) (v i)).length)) :
    PT R x (fun i => rows (joinRows (f i) (v i))) := by
  have z := h.localInput
  have check := z.left.same (PT.const z.input [])
  have ok := check.ite (PT.const z.input [false]) (PT.const z.input [true])
  have all := h.everyRows (fun i j => 0 < (f i j).length) (ok.eq (fun j => by
    by_cases hz : f j.1 (record v j) = [] <;> simp [Factor.rows_empty,List.length_pos_iff,hz]))
  apply (all.iffBit (fun i => (Factor.join_pos _ _).symm)).split
  · exact (PT.const (h.input.pull Subtype.val) []).eq (fun j => by
      have hh := (ScalePT.bit_false _).mp j.property
      dsimp only at hh
      rw [List.length_pos_iff,not_not] at hh
      rw [hh]; rfl)
  · exact join_pt (h.pull Subtype.val) (fun j => (ScalePT.bit_true _).mp j.property)
      (hb.pull Subtype.val)

theorem PT.functionRows [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i j, Fintype (Q i j)]
    (h : PT R x (fun i => table (fun j => table (g i j) (q i j).data) (l i).data))
    (hb : Bound R (fun i => Fintype.card (∀ j, Q i j))) :
    PT R x (fun i => table (Factor.key (l i) (g i)) (Factor.order (l i) (q i)).data) := by
  apply PT.eq (h.joinRowsTotal (f := fun i j => (q i j).data.map (g i j)) ?_)
  · intro i
    rw [table,Factor.order_eq]
  · apply hb.mono
    intro i
    rw [← Factor.order_eq,List.length_map,GramDot.length_order]

end IntervalSums.Machine
