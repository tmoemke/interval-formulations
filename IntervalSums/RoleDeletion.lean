/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleRefresh
public import IntervalSums.PairDraw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deletion for one coordinate of a simultaneous draw

The choice of slots for one computation is independent of every
outgoing list taken together. All comparison seeds and earlier
observations are fixed during this calculation.
-/
namespace IntervalSums
open Finset Classical Flow
noncomputable section

namespace Flow.Law
variable {R : Type} [Fintype R] [DecidableEq R] {X Y : R → Type}
    [∀ j, Fintype (X j)] (w : ∀ j, Law (X j)) (a : R)
    (out : ∀ j, X j → Y j) (hn : (w a).Normal)

include hn in
theorem delete_one (f : X a → ℝ) (c : ℝ)
    (indep : ∀ g : Y a → ℝ, (w a).avg (fun x => f x * g (out a x)) =
      c * (w a).avg (fun x => g (out a x))) (g : (∀ j, Y j) → ℝ) :
    (together w).avg (fun z => f (z a) * g (fun j => out j (z j))) =
      c * (together w).avg (fun z => g (fun j => out j (z j))) := by
  rw [← refresh w a hn,← refresh w a hn (fun z => g (fun j => out j (z j))),← avg_scale]
  apply avg_congr
  intro i _
  let z := (together w).draw i
  have he (x : X a) : (fun j => out j (Function.update z a x j)) =
      Function.update (fun j => out j (z j)) a (out a x) := by
    funext j
    by_cases h : j = a
    · subst j
      simp only [Function.update_self]
    rw [Function.update_of_ne h,Function.update_of_ne h]
  change (w a).avg (fun x => f (Function.update z a x a) *
      g (fun j => out j (Function.update z a x j))) =
    c * (w a).avg (fun x => g (fun j => out j (Function.update z a x j)))
  simp only [Function.update_self,he]
  exact indep (fun y => g (Function.update (fun j => out j (z j)) a y))

end Flow.Law

namespace Upper.NamedKey.GridFit.Draw
open Comparison.Pivot.Band
variable {q t l a b : ℕ} {X I C : Type}
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [∀ j, Nonempty (I ↪ Child q t l j)]
    (G : Grid a q l) (G' : Grid b q l)
    (x : Fin (perfect a).size → ℝ) (x' : Fin (perfect b).size → ℝ)
    (cut cut' : X → ℝ) (u : (I ⊕ C) ≃ Fin (slots q t l))
    (μ : Law Bool) (v : Bool → Law X)

theorem paired_selection (hμ : μ.Normal) (hv : ∀ j, (v j).Normal)
    (f : (I ↪ Place q t l) → ℝ) (g : (Place q t l → PairMarked X q l) → ℝ) :
    (experiment μ v q t l).avg (fun z => f z.sel *
      g (pairTruth G G' x x' cut cut' u z).children) =
    (Sample.selections (Child q t l) I μ).avg f *
      (experiment μ v q t l).avg (fun z => g (pairTruth G G' x x' cut cut' u z).children) := by
  have hn := Sample.selections_normal (Child q t l) (I := I) hμ
  rw [pair_deletion G G' x x' cut cut' u μ v g hμ hv (fun e a => f e * a),
    pair_deletion G G' x x' cut cut' u μ v g hμ hv (fun _ a => a),Law.avg_const _ hn]
  simp only [Law.avg_scale]
  simp only [Law.avg,sum_mul,mul_assoc]

end Upper.NamedKey.GridFit.Draw
end
end IntervalSums
