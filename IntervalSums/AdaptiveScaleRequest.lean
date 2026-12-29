/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleBranch
public import IntervalSums.AdaptiveQueryPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Four-tape implementation with compressed endpoint states as inputs

The input gives the successive views, rational prices and scales, and
any additional exact contributions as weighted endpoint lists. Neither
the true counts nor even the two reported functions are part of the input.
-/
namespace IntervalSums.AdaptiveScale.Carry
open Adaptive Machine

variable {ι : Type} {R b m : ι → ℕ} {x : ι → Tape}
    {v : ι → View} {J : ι → Cell} {L δ : ι → ℚ}

theorem counts_pt (d : Bool) (hv : PT R x (fun i => (v i).code))
    (hJ : PT R x (fun i => (J i).code)) (hb : PT R x (fun i => field (b i)))
    (hm : PT R x (fun i => field (m i))) :
    PT R x (fun i => table counted (counts d (b i) (m i) (v i) (J i))) := by
  have ht := hv.afterNat.afterNat
  have top : PT R x (fun i => field ((v i).top d)) := by
    cases d
    · exact hv.afterNat.firstNat
    · exact hv.firstNat
  exact (hm.pair (top.subNat (Tree.mass_pt d ht hJ))).pair (pieces_pt d ht hJ hb hm)

def Data.tape (z : Data) :=
  Frame.encode (Frame.encode (field z.base) z.root.code)
    (Frame.encode z.view.code (Frame.encode (table weighted z.minus) (table weighted z.plus)))

theorem Data.pt {z : ι → Data} (h : PT R x (fun i => (z i).tape))
    (hm : PT R x (fun i => field (m i))) :
    PT R x (fun i => ((z i).inc (m i)).tape) := by
  unfold tape at h
  have f (d : Bool) := counts_pt d h.right.left h.left.right h.left.left hm
  exact ((f true).pair h.right.right.left).pair ((f false).pair h.right.right.right)

def Cut.tape (v : Cut) :=
  Frame.encode (field v.m) (Frame.encode (Frame.encode (field v.a) (field v.n))
    (Frame.encode (Frame.encode (ratField v.s) (ratField v.t))
      (Frame.encode [v.rise] v.data.tape)))

theorem Cut.pt {w : ι → Cut} (h : PT R x (fun i => (w i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => (Cut.op (L i) (δ i) (w i)).tape) := by
  unfold tape at h
  have t := h.right.right.right
  exact h.left.pair (h.right.left.pair ((hl.pair hd).pair
    (h.right.right.left.pair (t.left.pair (Data.pt t.right h.left)))))

theorem Cut.list_pt {l : ι → List Cut} (h : PT R x (fun i => table tape (l i)))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i))) :
    PT R x (fun i => table Command.tape ((l i).map (op (L i) (δ i)))) := by
  have z := h.localInput
  have g := z.right.comp ((hl.pair hd).pull (fun j : StepIndex l => j.1))
  exact h.mapTable (fun i => op (L i) (δ i)) (Cut.pt z.left g.left g.right)

namespace Request

def input (v : Request) :=
  Frame.encode (Frame.encode v.init.input (table Cut.tape v.cuts))
    (Frame.encode (ratField v.L)
      (Frame.encode (Frame.encode (ratField v.s) (field v.n))
        (Frame.encode (Frame.encode (field v.j) (field v.batch))
          (Frame.encode (Frame.encode (field v.base) v.root.code) v.view.code))))

def cost (v : Request) := v.input.length + v.init.levels

theorem prepare : PT cost input (fun v => v.evaluator.input) := by
  have h : PT cost input input := PT.id ((Bound.base _).mono (fun _ => Nat.le_add_right _ _))
  unfold input at h
  have cfg := h.left.left
  unfold Init.input at cfg
  have ops := Cut.list_pt h.left.right h.right.left cfg.right
  have loc := h.right.right.right.left
  have d := h.right.right.right.right
  have report (w : Bool) := View.read_pt w true d.right d.left.right (d.left.left.addNat loc.left)
  exact (h.left.left.pair ops).pair (h.right.left.pair
    (h.right.right.left.pair (loc.pair ((report true).pair (report false)))))

theorem pt : PT cost input output := by
  have h : Bound cost (fun v => v.evaluator.cost) :=
    prepare.output.add ((Bound.base cost).mono (fun _ => Nat.le_add_left _ _))
  exact prepare.comp ((Check.pt.pull evaluator).relax h)

/-- One uniform machine uses a polynomial in the raw input length plus
the number of grid levels. This includes cap tests, generation of the two
profiles, the terminal query and the arithmetic for the final estimate. -/
theorem tapes : Tapes cost input output := pt.tapes

end Request
end IntervalSums.AdaptiveScale.Carry
