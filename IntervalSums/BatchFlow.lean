/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EdgeTables
public import IntervalSums.DependencyWalk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A flow of comparison walks

The LP family contains neither the tapes nor the thresholds as indices.
Once masses are fixed, both may be chosen locally, subject to agreement
on the walks shared at an edge. A state may carry any subfamily of walks.
-/
namespace IntervalSums.Comparison.Batch
open Finset Flow System Transcript Adaptive
noncomputable section

variable {S J ι C : Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
    [Fintype ι] [DecidableEq ι] {p T d : ℕ} (G : System S J)
    (h : ℕ) (keep : S → Finset ι)
    (entry : J → Record (ι × Slot T) (Probe T) Reply → C) (zero : C)

def layout : Layout S J (ι × Slot T) Reply (Probe T) C :=
  ⟨entry,support ι h T,fun s => keep s ×ˢ univ,zero⟩

structure Schedule (G : System S J) (keep : S → Finset ι) (p T d : ℕ) where
  tapes : J → ι → Tape p T
  thresholds : J → ι → Number d
  edgeTapes : S → ι → Tape p T
  edgeThresholds : S → ι → Number d
  shared : ∀ t i s, G.port t i = some s → ∀ r ∈ keep s,
    tapes t r = edgeTapes s r ∧ thresholds t r = edgeThresholds s r

variable (q : Schedule G keep p T d)

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι] in
theorem rows_closed (s : Finset ι) : ClosedRel (dep (T := T)) (s ×ˢ univ) := by
  rintro ⟨j,i⟩ hi ⟨r,l⟩ ⟨h,_⟩
  change r = j at h
  subst r
  exact mem_product.mpr ⟨(mem_product.mp hi).1,mem_univ _⟩

def chooseWalks (q : Schedule G keep p T d) : Choice G (layout h keep entry zero) where
  f t := queries h (q.tapes t) (q.thresholds t)
  dep _ := dep
  time _ x := time x.2
  edge s := queries h (q.edgeTapes s) (q.edgeThresholds s)
  causal _ := causal h _ _
  decreases _ _ _ hij := hij.2
  covered _ _ _ := mem_support ..
  closed := by
    intro t i
    unfold portSlots
    cases G.port t i with
    | none => exact fun _ h => (notMem_empty _ h).elim
    | some s => exact rows_closed (keep s)
  shared := by
    intro t i s hs x
    funext j
    by_cases hj : j.1 ∈ keep s
    · obtain ⟨ht,ha⟩ := q.shared t i s hs j.1 hj
      simp only [record,queries,ht,ha]
    · simp [record,layout,hj]
  included _ _ := mem_support ..
  determined := by
    intro s x y he
    exact record_congr (causal h (q.edgeTapes s) (q.edgeThresholds s)) (rows_closed (keep s)) he

/-- Only edge conservation and marginalization are needed. Nothing is
assumed about independence between answers in separate walks. -/
theorem lift {W : Table C} {ρ : S → ℝ}
    (r : Equations G W (layout h keep entry zero) ρ) (q : Schedule G keep p T d) :
    let b := layout h keep entry zero
    let a := chooseWalks G h keep entry zero q
    ∃ L, (expand G (views G b)).Realizes L (Choice.initial ρ)
        (fun z => W.mass (full a.plan z)) ∧
      G.Realizes (L.map (Flow.Tree.map Prod.fst)) ρ
        (fun t => W.mass (entry t (blank _ _ _))) :=
  (chooseWalks G h keep entry zero q).realize r

end
end IntervalSums.Comparison.Batch
