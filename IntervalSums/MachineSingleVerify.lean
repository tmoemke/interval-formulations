/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePresent

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The common checks for a panel or a sparse transcript -/
namespace IntervalSums.Machine.Single.Names
open Words.Dimensions Words.Threshold Comparison.Pivot.Band
open Anchor.Subdivision.Slice Anchor.Subdivision.Slice.Rational

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n a D d f k l r : ι → ℕ} {x : ι → Tape}
    {S : ι → Finset ℚ} {w : ι → ℚ} {c : ι → Rational.Cell}
    {e : (i : ι) → LeafName (n i) (D i) (f i)}
    {j : (i : ι) → Fin (perfect (a i)).size}
    {v : (i : ι) → Rational.Guess (n i) (S i)}

variable {K : (i : ι) → Finset (Fin (perfect (a i)).size)}
    {E : (i : ι) → ↥(K i) → LeafName (perfect (a i)).size (D i) (f i)}
    {b : (i : ι) → Rational.Guess (perfect (a i)).size (S i)}

theorem priced {p : ι → Prop} [∀ i, Decidable (p i)] (h : TestsPT R x p) :
    PT R x (fun i => ratField (if p i then 1 else 0)) :=
  (h.ite (PT.const h.input (ratField 1)) (PT.const h.input (ratField 0))).eq (by
    intro i
    by_cases hp : p i <;> simp [hp])

theorem verify_pt (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hc : PT R x (fun i => Cells.code (c i)))
    (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·))))
    (hv : PT R x (fun i => Catalog.sorted (b i)))
    (he : PT R x (fun i => book (fun j => Physical.leaf (E i j))))
    (hpow : Bound R (fun i => 2^a i)) (hb : Bound R (fun i => 2^(f i+1))) :
    TestsPT R x (fun i => ∀ j, check (b i) (a i) (D i) (2^f i) (c i) j.val (E i j)) := by
  apply every he
  intro κ ix y j hy hj hu
  exact check_pt (hy.comp (ha.pull ix)) (hy.comp (hD.pull ix)) (hy.comp (hf.pull ix))

    (hy.comp (hc.pull ix)) (hy.comp (hS.pull ix)) (hy.comp (hv.pull ix))
    hj hu (hpow.pull ix) (hb.pull ix)

theorem project {e : (i : ι) → ↥(K i) → Tape}
    (h : PT R x (fun i => book (fun j => Frame.encode (Physical.leaf (E i j)) (e i j)))) :
    PT R x (fun i => book (fun j => Physical.leaf (E i j))) := by
  unfold book at h ⊢
  have y := h.localInput
  exact h.tabulate _ (y.left.left.pair y.left.right.left)

theorem site_size (hS : PT R x (fun i => table ratField ((S i).sort (· ≤ ·)))) :
    PT R x (fun i => ticks (S i).card) :=
  hS.size.eq (by intro i; simp)

end IntervalSums.Machine.Single.Names
