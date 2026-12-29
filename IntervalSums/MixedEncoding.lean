/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The LP coefficients named by the output tape
The printed sparse columns have unambiguous reward, charge and
incidence data even for parallel arcs.
-/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord MixedTransfer
noncomputable section

variable (C : Case)

abbrev Packet := ℚ × Option (C.I × ℚ) × List (Exact C.G C.I C.n)

def encode (z : C.Packet) :=
  Frame.encode (ratField z.1) (Frame.encode (table C.pair z.2.1.toList)
    (table C.name z.2.2))

theorem pair_inj : Function.Injective C.pair := by
  intro u v e
  obtain ⟨a,b⟩ := frame_pair e
  exact Prod.ext (C.data.ni a) (Codec.rat.injective b)

theorem encode_inj : Function.Injective C.encode := by
  intro u v e
  obtain ⟨a,b⟩ := frame_pair e
  obtain ⟨g,h⟩ := frame_pair b
  have t := List.map_injective_iff.mpr C.pair_inj (Words.Lists.Input.rows_injective g)
  apply Prod.ext (Codec.rat.injective a)
  apply Prod.ext _ (List.map_injective_iff.mpr C.name_inj (Words.Lists.Input.rows_injective h))
  cases h₁ : u.2.1 <;> cases h₂ : v.2.1 <;> simp [h₁,h₂] at t ⊢
  assumption

variable (q : ℕ) (H : C.Graph q) (b : ℚ)

def packet (t : (C.printer q H).Arc) : C.Packet :=
  let v := t.val.1.val.val.1
  (C.due v,C.donation v,C.credit v)

def entries : Output (C.printer q H).Arc (Exact C.G C.I C.n) C.I where
  exact d t := ServiceDP.weight d (C.packet q H t).2.2
  reward i t := C.component i (C.packet q H t).2.1
  price t := (C.packet q H t).1

open scoped Classical in
theorem polytope_eq :
    C.polytope q H b = projected (C.entries q H) (C.printer q H).grammar b := by
  classical
  rfl

theorem packet_columns :
    let F := C.printer q H
    let d := (C.book false).common H
    Function.Injective d.tuple ∧ Function.Injective d.productRule ∧
    Function.Injective H.arc ∧ Function.Injective C.name ∧ Function.Injective C.encode ∧
    C.form q H b =
      Frame.encode (ratField b)
      (Frame.encode (table d.tuple F.nodes)
      (Frame.encode (table d.tuple F.roots)
        (table (Listing.column F.grammar (d.tuple ∘ Subtype.val) (d.productRule ∘ Subtype.val)
          H.arc (C.encode ∘ C.packet q H)) F.arcs.attach))) := by
  obtain ⟨hs,ht,ha⟩ := (C.book false).product_names H
  refine ⟨hs,ht,ha,C.name_inj,C.encode_inj,?_⟩
  let d := (C.book false).common H
  have eq := (C.printer q H).correct_columns d.tuple d.productRule H.arc
    (fun t => C.payload false t.1.val.val.1)
  exact congrArg (fun a => Frame.encode (ratField b)
    (Frame.encode (table d.tuple (C.printer q H).nodes)
    (Frame.encode (table d.tuple (C.printer q H).roots) a))) eq.symm

end
end IntervalSums.MixedPivot.Case
