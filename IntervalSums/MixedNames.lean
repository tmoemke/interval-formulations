/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedPayload

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Distinct states and production names -/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord
noncomputable section

variable (C : Case)

theorem block_inj {n : ℕ} : Function.Injective (block (n := n)) := by
  intro K L h
  obtain ⟨a,b⟩ := frame_pair h
  obtain ⟨c,d⟩ := frame_pair b
  exact Prod.ext (Fin.ext (Codec.nat.injective a))
    (Prod.ext (Fin.ext (Codec.nat.injective c)) (List.cons.inj d).1)

theorem pivot_inj : Function.Injective C.pivot := by
  intro p q h
  obtain ⟨a,b⟩ := frame_pair h
  exact Subtype.ext (Prod.ext (block_inj a) (C.inj (frame_pair b).1))

theorem node_inj : Function.Injective C.node := by
  rintro (K|⟨p,k⟩) (L|⟨q,j⟩) h
  · exact congrArg Sum.inl (block_inj (frame_pair h).2)
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · obtain ⟨a,b⟩ := frame_pair (frame_pair h).2
    have e : p = q := Subtype.ext (Prod.ext (block_inj (frame_pair a).1) (C.inj (frame_pair a).2))
    subst q
    have e : k = j := Fin.ext (Codec.nat.injective b)
    rw [e]

theorem raw_inj : Function.Injective C.raw := by
  rintro (⟨p,e⟩|⟨p,k,y⟩|p) (⟨q,f⟩|⟨q,j,z⟩|q) h
  · obtain ⟨a,b⟩ := frame_pair (frame_pair h).2
    exact congrArg Sum.inl (Prod.ext (C.pivot_inj a) (C.inj (frame_pair b).1))
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · obtain ⟨a,b⟩ := frame_pair (frame_pair (frame_pair h).2).2
    have e := C.pivot_inj a
    subst q
    have hk : k = j := Fin.ext (Codec.nat.injective (frame_pair b).1)
    have hy : y = z := (List.cons.inj (frame_pair (frame_pair b).2).1).1
    rw [hk,hy]
  · exact absurd (frame_pair (frame_pair h).2).1 (by decide)
  · exact absurd (frame_pair h).1 (by decide)
  · exact absurd (frame_pair (frame_pair h).2).1 (by decide)
  · exact congrArg Sum.inr (congrArg Sum.inr (C.pivot_inj (frame_pair (frame_pair h).2).2))

def state (s : Node C.X C.B) := Frame.encode (C.node s) (slot s).code

def entry (solve : Bool) (t : Act C.X C.B) :=
  Frame.encode (cmd t).code (Frame.encode (field (C.P.u (cmd t).pivot))
    (Listing.column (grammar C.X C.B) C.state C.raw C.key (C.payload solve) t))

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {D : ι → Case}
    {p : (i : ι) → Pivot (D i).X (D i).B} {K : (i : ι) → Block (D i).n}

theorem count_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => field (Fintype.card (D i).I)) := by
  have a : PT R x (fun i => table (D i).data.ask (ordered (D i).I)) := h.right.right.right.left
  exact a.size.countNat.eq (by intro i; simp [ordered])

theorem capacity_pt (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => field ((D i).P.u (p i).pos)) :=
  PT.lookup (v := fun i => (p i).edge.1) (key := fun _ j => field j.val)
    (val := fun i j => field ((D i).P.u j.val)) (l := fun i => List.finRange ((D i).n+1))
    h.right.right.left g.right.right.left (fun _ _ h => Fin.ext (Codec.nat.injective h))
    (fun _ => List.nodup_finRange _) (by simp)

theorem root_pt (h : PT R x (fun i => (D i).input)) :
    PT R x (fun i => block (initial (D i).n)) :=
  (PT.const h.input (field 0)).pair (h.right.left.countNat.pair (PT.const h.input [false]))

theorem initial_pt (h : PT R x (fun i => (D i).input))
    (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => [decide (K i = initial (D i).n)]) := by
  apply (g.same (root_pt h)).eq
  intro i
  by_cases e : K i = initial (D i).n
  · simp [e]
  · have ne := block_inj.ne e
    simp [e,ne]

theorem pivotKey_pt (g : PT R x (fun i => (D i).pivot (p i))) :
    PT R x (fun i => (D i).pivotKey (p i)) :=
  g.left.pair g.right.left

theorem lenBlock_pt (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => field (len (K i))) :=
  g.right.left.subNat g.left

theorem cell_pt (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => (cell (K i)).code) :=
  (g.left.addNat (PT.const g.input (field 1))).append g.right.left

theorem begin_pt (g : PT R x (fun i => block (K i))) :
    PT R x (fun i => (D i).state (beginAt (K i))) :=
  ((PT.const g.input [false]).pair g).pair (cell_pt g)

theorem atScan_pt {k : (i : ι) → Fin ((p i).offers.length+1)}
    (g : PT R x (fun i => (D i).pivot (p i)))
    (a : PT R x (fun i => field (k i).val)) :
    PT R x (fun i => (D i).state (atScan (p i) (k i))) :=
  ((PT.const g.input [true]).pair ((pivotKey_pt g).pair a)).pair (cell_pt g.left)

end
end IntervalSums.MixedPivot.Case
