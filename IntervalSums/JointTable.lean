/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointRaw
public import IntervalSums.IndexedRows
public import IntervalSums.LinearRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Linear constraints for simultaneous raw and proxy experiments

The equations for each source are imposed with every other entry fixed.
The same construction can be iterated in any finite grouping. Extra checks
at a verifier or a branch remove forbidden entries by linear equations.
-/
namespace IntervalSums.Labels.Multi.Joint
open Classical Finset Experiment
noncomputable section

abbrev Space (C : Type) := Submodule ℝ (C → ℝ)

variable {C D P Q I : Type} {q : I → ℕ} (V : Space C) (W : Space D)

structure Feasible (w : C → ℝ) : Prop where
  nonneg : ∀ c, 0 ≤ w c
  eqs : w ∈ V

def joint : Space (C × D) where
  carrier := {w | (∀ d, (fun c => w (c,d)) ∈ V) ∧ (∀ c, (fun d => w (c,d)) ∈ W)}
  zero_mem' := ⟨fun _ => V.zero_mem,fun _ => W.zero_mem⟩
  add_mem' := fun hv hw => ⟨fun d => V.add_mem (hv.1 d) (hw.1 d),
    fun c => W.add_mem (hv.2 c) (hw.2 c)⟩
  smul_mem' := fun a _ hv => ⟨fun d => V.smul_mem a (hv.1 d),
    fun c => W.smul_mem a (hv.2 c)⟩

def checks (ok : C → Prop) : Space C where
  carrier := {w | w ∈ V ∧ ∀ c, ¬ok c → w c = 0}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun hv hw => ⟨V.add_mem hv.1 hw.1,
    fun c hc => by simp [hv.2 c hc,hw.2 c hc]⟩
  smul_mem' := fun a _ hv => ⟨V.smul_mem a hv.1,fun c hc => by simp [hv.2 c hc]⟩

def Reads (R : Experiment P C) : Prop := ∀ w, Feasible V w → R.Good w

variable {V W} {R : Experiment P C} {S : Experiment Q D}
    {v : C → ℝ} {w : D → ℝ} {u : C × D → ℝ}

theorem Feasible.left (h : Feasible (joint V W) u) (d : D) :
    Feasible V (fun c => u (c,d)) :=
  ⟨fun _ => h.nonneg _,h.eqs.1 d⟩

theorem Feasible.right (h : Feasible (joint V W) u) (c : C) :
    Feasible W (fun d => u (c,d)) :=
  ⟨fun _ => h.nonneg _,h.eqs.2 c⟩

theorem Feasible.pair (hv : Feasible V v) (hw : Feasible W w) :
    Feasible (joint V W) (fun p => v p.1 * w p.2) := by
  refine ⟨fun p => mul_nonneg (hv.nonneg p.1) (hw.nonneg p.2),fun d => ?_,fun c => ?_⟩
  · simpa only [Pi.smul_def,smul_eq_mul,mul_comm (w d)] using V.smul_mem (w d) hv.eqs
  exact W.smul_mem (v c) hw.eqs

theorem Feasible.enforce (h : Feasible V v) {ok : C → Prop}
    (ho : ∀ c, 0 < v c → ok c) : Feasible (checks V ok) v :=
  ⟨h.nonneg,h.eqs,fun c hc => le_antisymm (le_of_not_gt (mt (ho c) hc)) (h.nonneg c)⟩

theorem Feasible.mix [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (v : I → C → ℝ) (h : ∀ i, Feasible V (v i)) :
    Feasible V (fun c => ∑ i, p i * v i c) := by
  refine ⟨fun c => sum_nonneg fun i _ => mul_nonneg (hp i) ((h i).nonneg c),?_⟩
  have he : (fun c => ∑ i, p i * v i c) = ∑ i, p i • v i := by
    funext c
    simp [sum_apply]
  rw [he]
  exact V.sum_mem fun i _ => V.smul_mem (p i) (h i).eqs

theorem Reads.parallel (h : Reads V R) (k : Reads W S) :
    Reads (joint V W) (R.parallel S) :=
  fun _ hu => good_parallel _ _ _ ⟨hu.nonneg,
    fun _ _ _ => h _ (hu.left _),fun _ _ _ => k _ (hu.right _)⟩

theorem Reads.checked (h : Reads V R) (ok : C → Prop) : Reads (checks V ok) R :=
  fun _ hv => h _ ⟨hv.nonneg,hv.eqs.1⟩

theorem Reads.labels [Fintype I] (h : Reads V R) (hv : Feasible V v)
    (T : Thresholds R.ord q) (fit : Fits T R.allows) :
    ∃ L, R.Realizes v T L :=
  realize _ _ T fit (h _ hv)

theorem panel {A : Type} [Fintype A] (ord : Q → Q → Prop) (read : Q → A → ℝ) (b : ℕ) :
    Reads (Panel.space ord read b) (raw ord (Panel.allows b) read (Panel.encode b)) :=
  fun _ hv => Panel.Legal.good ⟨hv.eqs,hv.nonneg⟩

theorem raw_point {A : Type} [Fintype A] (ord : Q → Q → Prop) (read : Q → A → ℝ)
    (b : ℕ) (y : Q → A) (hy : ∀ p r, ord p r → read p (y p) ≤ read r (y r)) :
    Feasible (Panel.space ord read b) (Panel.truth b y) := by
  have h := Panel.truth_legal b y hy
  exact ⟨h.nonneg,h.toIdentities⟩

theorem finite_rows [Fintype C] (V : Space C) :
    ∃ row : C → C → ℝ, ∀ v, Feasible V v ↔
      (∀ c, 0 ≤ v c) ∧ ∀ i, ∑ c, v c * row i c = 0 := by
  obtain ⟨row,h⟩ := linear_rows V
  exact ⟨row,fun v => ⟨fun hv => ⟨hv.nonneg,(h v).mp hv.eqs⟩,
    fun hv => ⟨hv.1,(h v).mpr hv.2⟩⟩⟩

end
end IntervalSums.Labels.Multi.Joint
