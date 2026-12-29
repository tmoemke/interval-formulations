/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a table after exposing a dependency-closed set

The numerical time only certifies that dependencies are acyclic. A set of
exposed slots can contain late answers even when some earlier, unrelated
answers remain unread. Move all exposed slots to the front, preserving
the order within each part. Every dependency still points backwards.
-/

namespace IntervalSums.Comparison.Adaptive
open Finset Flow
noncomputable section

variable {D A Q C : Type} {dep : D → D → Prop} {time : D → ℕ}
    {f : (D → A) → D → Q} {s : Finset D}

/-- The request at slot i only uses answers at slots j with dep i j. -/
def CausalRel (dep : D → D → Prop) (f : (D → A) → D → Q) : Prop :=
  ∀ i x y, (∀ j, dep i j → x j = y j) → f x i = f y i

def ClosedRel (dep : D → D → Prop) (s : Finset D) : Prop :=
  ∀ i ∈ s, ∀ j, dep i j → j ∈ s

variable [DecidableEq D]

def reschedule (time : D → ℕ) (s : Finset D) (i : D) : ℕ :=
  if i ∈ s then time i else s.sup time + 1 + time i

theorem reschedule_closed (time : D → ℕ) (s : Finset D) :
    Closed (reschedule time s) s := by
  intro i hi j hj
  by_contra hn
  rw [reschedule, if_neg hn, reschedule, if_pos hi] at hj
  have he : time i ≤ s.sup time := le_sup hi
  omega

theorem reschedule_decreasing (ht : ∀ i j, dep i j → time j < time i)
    (hs : ClosedRel dep s) (i j : D) (hij : dep i j) :
    reschedule time s j < reschedule time s i := by
  have hlt := ht i j hij
  by_cases hi : i ∈ s
  · simpa only [reschedule, if_pos hi, if_pos (hs i hi j hij)] using hlt
  rw [reschedule, reschedule, if_neg hi]
  split <;> omega

theorem CausalRel.reschedule (hc : CausalRel dep f)
    (ht : ∀ i j, dep i j → time j < time i) (hs : ClosedRel dep s) :
    Causal (reschedule time s) f :=
  fun i x y h => hc i x y fun j hj => h j (reschedule_decreasing ht hs i j hj)

/-- The exposed record is determined by the answers in its own slots. -/
theorem record_congr (hc : CausalRel dep f) (hs : ClosedRel dep s)
    {x y : D → A} (h : ∀ i ∈ s, x i = y i) : record f s x = record f s y := by
  funext i
  by_cases hi : i ∈ s
  · have he := hc i x y fun j hj => h j (hs i hi j hj)
    simp only [record, if_pos hi, h i hi, he]
  simp only [record, if_neg hi]

variable [Fintype D] [Fintype A] [DecidableEq A]

theorem read_rel (W : Table C) (entry : Record D Q A → C) (S : Finset (Record D Q A))
    (hw : Allows W entry S) (hc : CausalRel dep f)
    (ht : ∀ i j, dep i j → time j < time i) (he : ∀ s x, record f s x ∈ S)
    (hs : ClosedRel dep s) (x : D → A) :
    W.Read (fun y => entry (record f univ y)) (entry (record f s x)) (completions s x) :=
  read W entry S hw (hc.reschedule ht hs) he (reschedule_closed time s) x

theorem marginal_rel (W : Table C) (entry : Record D Q A → C) (S : Finset (Record D Q A))
    (hw : Allows W entry S) (hc : CausalRel dep f)
    (ht : ∀ i j, dep i j → time j < time i) (he : ∀ s x, record f s x ∈ S)
    (hs : ClosedRel dep s) (x : D → A) :
    (∑ y ∈ completions s x, W.mass (entry (record f univ y))) = W.mass (entry (record f s x)) :=
  (read_rel W entry S hw hc ht he hs x).total

end
end IntervalSums.Comparison.Adaptive
