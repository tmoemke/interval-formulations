/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedPivot
public import IntervalSums.MachineSingleSum
public import IntervalSums.AdaptiveCapProductPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating first-open pivots, scan positions and decisions
The finite lists include all legal pivots. A scan enumerates just the
eligible offers, with an additional state for its terminal. -/
namespace IntervalSums.MixedPivot.PivotOrder
open Machine ReaderData Single MixedService
open Enumerate (Input)
open scoped Classical
noncomputable section

def binary : Enumerate.Input Bool :=
  ⟨[false,true],by decide,by intro b; cases b <;> simp⟩

def indices (n : ℕ) : Enumerate.Input (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange _,fun _ => List.mem_finRange _⟩

def blocks (n : ℕ) : Enumerate.Input (Block n) :=
  prodOrder (indices (n+1)) (prodOrder (indices (n+1)) binary)

variable {V G I : Type} {n B : ℕ} (X : MixedService.Input V G I n)
    (es : Enumerate.Input (Letter G n B))

def candidates : Enumerate.Input (Block n × Letter G n B) := prodOrder (blocks n) es

def legal (u : Block n × Letter G n B) : Bool := ScalePT.bit (Possible X u.1 u.2)

def pivots : Enumerate.Input (Pivot X B) where
  data := ((candidates es).data.filter (legal X)).attachWith _
    (fun p h => (ScalePT.bit_true _).mp (List.mem_filter.mp h).2)
  nodup := by
    apply List.Nodup.of_map Subtype.val
    rw [List.attachWith_map_subtype_val]
    exact (candidates es).nodup.filter _
  complete p := by
    rw [List.mem_attachWith,List.mem_filter]
    exact ⟨(candidates es).complete _,(ScalePT.bit_true _).mpr p.property⟩

theorem pivots_map :
    (pivots X es).data.map Subtype.val = (candidates es).data.filter (legal X) :=
  List.attachWith_map_subtype_val _

variable [Fintype I]

def scans := sigmaOrder (pivots X es) fun p => prodOrder (indices p.offers.length) binary

def stages := sigmaOrder (pivots X es) fun p => indices (p.offers.length+1)

def nodes : Enumerate.Input (Node X B) := sumOrder (blocks n) (stages X es)

def actions : Enumerate.Input (Act X B) :=
  sumOrder (prodOrder (pivots X es) es) (sumOrder (scans X es) (pivots X es))

variable {ι : Type} {R m : ι → ℕ} {x : ι → Tape}

def index {n : ℕ} (j : Fin n) := field j.val

theorem index_pt (h : PT R x (fun i => ticks (m i))) :
    PT R x (fun i => table index (indices (m i)).data) :=
  h.finRows.tabulate (fun _ => index) h.finRows.localInput.left.countNat

def bit (b : Bool) : Tape := [b]

theorem bit_pt (h : Short R x) : PT R x (fun _ => table bit binary.data) :=
  PT.const h _

theorem get_pt {A : ι → Type} {e : (i : ι) → A i → Tape}
    {l : (i : ι) → List (A i)} {k : (i : ι) → Fin (l i).length}
    (h : PT R x (fun i => table (e i) (l i)))
    (hk : PT R x (fun i => ticks (k i).val)) :
    PT R x (fun i => e i ((l i).get (k i))) := by
  have d := h.dropRows hk (fun i => (k i).isLt.le)
  have z := d.eq (z := fun i => Frame.encode (e i ((l i).get (k i)))
    (table (e i) ((l i).drop ((k i).val + 1)))) (by
      intro i; rw [List.drop_eq_getElem_cons (k i).isLt]; rfl)
  exact z.left

end
end IntervalSums.MixedPivot.PivotOrder
