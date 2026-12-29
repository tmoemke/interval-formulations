/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RawExperiment
public import IntervalSums.BandExperiment
public import IntervalSums.Combine
public import IntervalSums.MultiMismatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Terminal raw and proxy labels

A joint table is read in two directions. Fixing a proxy record leaves
ordinary raw marginals. Fixing a raw answer leaves a conditional band
search. The two directions need not be independent. In particular the
mismatch formula uses the joint mass of the raw and proxy codes.
-/
namespace IntervalSums.Labels.Multi.Experiment
open Finset Flow Classical
noncomputable section

variable {Q A B C P I : Type} [Fintype I] {q : I → ℕ}

/-- The tail table, total mass and pairwise errors are all expressed
directly in the entries of the experiment. -/
structure Realizes (R : Experiment P C) (w : C → ℝ) (T : Thresholds R.ord q)
    (V : Law (Label q)) : Prop where
  tails : ∀ a, moments V a = R.mean w (T.tests.keys a) (fun x => ∏ i, T.tests.value i (a i) x)
  mass : V.avg (fun _ => 1) = R.mean w ∅ (fun _ => 1)
  mismatch : ∀ {i j : I}, i ≠ j → q i = q j →
    V.avg (fun x => |((x i).val : ℝ) - (x j).val|) =
      ∑ n ∈ Ico 1 (q i), R.mean w (pairKeys T i j n)
        (fun x => |probe T i n x - probe T j n x|)

theorem realize (R : Experiment P C) (w : C → ℝ) (T : Thresholds R.ord q)
    (fit : Fits T R.allows) (good : R.Good w) :
    ∃ V, R.Realizes w T V := by
  obtain ⟨V,hm,ht⟩ := joint T (R.family w good) fit
  exact ⟨V,fun a => congrFun hm a,ht,fun hij he =>
    Multi.mean_mismatch T (R.family w good) fit hm hij he⟩

variable [Fintype A] (ord : Q → Q → Prop) (allows : Finset Q → Prop)
    (read : Q → A → ℝ) (enc : ∀ K : Finset Q, (K → A) → B)
    (S : Experiment P C) (w : B × C → ℝ)

/-- Only proxy codes from admissible requests need raw marginal equations. -/
def RawSections : Prop :=
  ∀ K, S.allows K → ∀ z,
    RawMarginals allows enc (fun c => w (c,S.code K z)) ∧
    RawPairs ord allows read enc (fun c => w (c,S.code K z))

theorem raw_parallel
    (down : ∀ {K J : Finset Q}, K ⊆ J → allows J → allows K)
    (hn : ∀ c, 0 ≤ w c) (hr : RawSections ord allows read enc S w)
    (hs : ∀ K, allows K → ∀ y, S.Good (fun d => w (enc K y,d))) :
    ((raw ord allows read enc).parallel S).Good w := by
  refine good_parallel _ _ _ ⟨hn,?_,hs⟩
  intro K hk z
  exact raw_good ord allows read enc _ down (fun _ => hn _) (hr K hk z).1 (hr K hk z).2

/-- At the empty request the raw answer is unique. -/
theorem raw_empty (v : C → ℝ) (he : ∀ y c, w (enc ∅ y,c) = v c) :
    ((raw ord allows read enc).parallel S).mean w ∅ (fun _ => 1) =
      S.mean v ∅ (fun _ => 1) := by
  rw [read_both]
  have toLeft_empty : (∅ : Finset (Q ⊕ P)).toLeft = ∅ := by ext; simp
  have toRight_empty : (∅ : Finset (Q ⊕ P)).toRight = ∅ := by ext; simp
  rw [toLeft_empty,toRight_empty,interchange]
  simp only [raw,mul_one]
  rw [Fintype.sum_unique]
  simp only [he]

end
end IntervalSums.Labels.Multi.Experiment

namespace IntervalSums.Comparison.Pivot.Band.Observation
open Finset Classical Flow Anchor.Search Requests Labels.Multi Labels.Multi.Experiment
noncomputable section

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Requests} {C : Type}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    {H : Finset (Fin x.size)} (L : Rows C x s b U D)
    (t : Seed U hU) (F : Scale x m a b s) (P : ∀ K, D K → Fin x.size → Rule d)
    (E : Observation H s b U D)

/-- The section obtained by fixing a raw answer is represented by another
system of rows. It may have a different type of entries. -/
def HasRows (H : Finset (Fin x.size)) (v : C → ℝ) : Prop :=
  v L.zero = 0 ∧ ∃ (C' : Type) (L' : Rows C' x s b U D), L'.Coherent ∧ Local L' P ∧
    (∀ J : Finset (Fin x.size), J.card ≤ s → ∀ u, ∀ r ∈ available x s b U,
      (∀ j ∉ viewSlots x s b U J, r j = none) → v (L.entry J u r) = L'.W.mass (L'.entry J u r)) ∧
    ∀ K : Finset (Fin x.size), K.card ≤ s - H.card → ∀ u : D (H ∪ K),
      L.forget (show H ⊆ H ∪ K from subset_union_left) u =
      L'.forget (show H ⊆ H ∪ K from subset_union_left) u

theorem good_rows (hs : Sorted x m s P) (hh : H.card ≤ s)
    (v : C → ℝ) (hn : ∀ c, 0 ≤ v c) (hv : HasRows L P H v) :
    (E.experiment L t F P).Good v := by
  obtain ⟨hz,C',L',hc,hp,hr,hf⟩ := hv
  exact E.good_section L t F P v L' hc hp hs hh hn hz hr hf

variable {Q A B I : Type} [Fintype A] [Fintype I] {q : I → ℕ}
    (ord : Q → Q → Prop) (allows : Finset Q → Prop)
    (read : Q → A → ℝ) (enc : ∀ K : Finset Q, (K → A) → B) (w : B × C → ℝ)

def terminalRead :=
  (raw ord allows read enc).parallel (E.experiment L t F P)

/-- Simultaneous raw and proxy labels after a fixed observation. The pair
formula applies to every two slots of the same resolution. -/
theorem terminal (T : Labels.Multi.Thresholds (E.terminalRead L t F P ord allows read enc).ord q)
    (fit : Fits T (E.terminalRead L t F P ord allows read enc).allows)
    (down : ∀ {K J : Finset Q}, K ⊆ J → allows J → allows K)
    (hn : ∀ c, 0 ≤ w c) (hr : RawSections ord allows read enc (E.experiment L t F P) w)
    (hs : Sorted x m s P) (hh : H.card ≤ s)
    (hv : ∀ K, allows K → ∀ y, HasRows L P H (fun c => w (enc K y,c))) :
    ∃ V, (E.terminalRead L t F P ord allows read enc).Realizes w T V := by
  apply Labels.Multi.Experiment.realize _ _ T fit
  exact raw_parallel ord allows read enc _ w down hn hr fun K hk y =>
    E.good_rows L t F P hs hh _ (fun _ => hn _) (hv K hk y)

/-- When the blank raw section recovers the original proxy table,
the mass is exactly that of the earlier observation. -/
theorem terminal_total (hc : L.Coherent) (hp : Local L P) (hs : Sorted x m s P)
    (hh : H.card ≤ s) (he : ∀ y c, w (enc ∅ y,c) = L.W.mass c) :
    (E.terminalRead L t F P ord allows read enc).mean w ∅ (fun _ => 1) = E.total L t F P :=
  (raw_empty ord allows read enc _ w _ he).trans (E.mean_one L t F P hc hp hs hh)

end
end IntervalSums.Comparison.Pivot.Band.Observation
