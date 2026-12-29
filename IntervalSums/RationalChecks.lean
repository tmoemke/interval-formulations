/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalDemand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bounded loops for the annotation checks

Enumerate the active distances and depths and test the 96 slots
and their three roles. Nothing depends on the number of ranks.
-/
namespace IntervalSums.Enumerate
open Packets Geometry Protocol

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m : ℕ} {S A I Z : Type} [Fintype Z]
    {P : Instance n A S I Z} {L : Levels I H} {w : Z → ℝ}

def checkAll (m e : ℕ) (Q : ℕ → ℕ → Fin 96 → Fin 3 → Prop)
    (test : ∀ k d p i, Decidable (Q k d p i)) :
    Decidable (∀ k d, live m e k d → ∀ p i, Q k d p i) := by
  letI := test
  refine decidable_of_iff (∀ k < Full.cap m, ∀ d ≤ k+(m-k/2), k ≤ e+d → ∀ p i, Q k d p i) ?_
  exact ⟨fun h k d a => h k a.1 d a.2.2 a.2.1,fun h k a d b c => h k d ⟨a,c,b⟩⟩

def checkUpdate (b : Tag n m) (bit : Bool) (x : Option (Tag n m)) :
    Decidable (update b bit x) := by
  cases x <;> simp only [update] <;> infer_instance

namespace Coordinates
variable (C : Coordinates P L w)

theorem opens_iff (b : Tag n m) (e l u : ℕ) :
    (∀ k < Full.cap m, k ≤ e → C.name b e l k 0 =
      originName (C.eval (e-k)) l u) ↔ opens P L w b e l u := by
  unfold opens
  refine forall_congr' fun k => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [C.grid_eq b,C.origin_eq]
  exact (reader_injective (coord_ge n _ _) (precision_pos m k)).eq_iff.symm

def checkOpen (b : Tag n m) (e l u : ℕ) :
    Decidable (opens P L w b e l u) := decidable_of_iff _ (C.opens_iff b e l u)

def checkCorrect (b : Tag n m) (T : Marks.Tree) (e l u : ℕ) :
    Decidable (Protocol.correct P L w b T e l u) := by
  unfold Protocol.correct
  refine checkAll m e (fun k d p i => (task P L w b e l k d p i).holds T e l u) ?_
  intro k d p i
  rw [← C.request_eq]
  exact checkHolds ..

def checkStep (e l s u : ℕ) (b : Tag n m) (x y : Option (Tag n m)) :
    Decidable (step P L w e l s u b x y) := by
  letI := C.checkOpen b (e+1) l u
  letI := checkUpdate b false x
  letI := checkUpdate b true y
  let Q := fun k d p i =>
    let g := task P L w b (e+1) l k d p i
    g.localTest e l s u ∧ (0 < g.fuel →
      relay P L w e l s k d p i (g.down e 0) x ∧
      relay P L w e s u k d p i (g.down e 1) y)
  haveI test : ∀ k d p i, Decidable (Q k d p i) := by
    intro k d p i
    letI := C.checkRelay b e l l s k d 0 p i x
    letI := C.checkRelay b e l s u k d 1 p i y
    letI : Decidable ((task P L w b (e+1) l k d p i).localTest e l s u) := by
      rw [← C.request_eq]
      exact checkLocal ..
    letI : Decidable (0 < (task P L w b (e+1) l k d p i).fuel) :=
      inferInstanceAs (Decidable (0 < k+(m-k/2)-d))
    dsimp only [Q]
    infer_instance
  letI := checkAll m (e+1) Q test
  unfold step
  infer_instance

end Coordinates
end IntervalSums.Enumerate

