/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JointStorage
public import IntervalSums.PointBundle
public import IntervalSums.PhysicalRead

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# List tests on the counted record family

Fix a tuple and the seed vector. A row is chosen simultaneously at all
source occurrences. There is only one raw panel for the whole tuple.
Each truthful word determines the answers. Its weight here can include
the probability of a shift or the number of occurrences of the tuple.

After passing to signed combinations we no longer have product weights.
A nonnegative function of all observed labels still has nonnegative
expectation if the stored entries have nonnegative mass.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Labels Labels.Multi Labels.Multi.Joint
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n m P r : ℕ} {Q Ω : Type}
    (key : Answer n m P r → Q) (F : AllocationFamily m) (H : PhysicalHeaders m)
    (ord : Q → Q → Prop) (read : Q → Answer n m P r → ℝ)
    (a : Ω → Q → Answer n m P r)
    (v : Ω → ∀ i, Option (Row F H P i) → ℝ) (mass : Ω → ℝ)

def entries (ω : Ω) (p : Records F H n P r Q) : ℝ :=
  mass ω * (Panel.truth 8 (a ω) p.1 * ∏ i, v ω i (p.2 i))

theorem support (ha : ∀ ω q, key (a ω q) = q) (hv : ∀ ω i, v ω i none = 0)
    (ω : Ω) (p : Records F H n P r Q) (hp : 0 < entries F H a v mass ω p) :
    supported key F H p := by
  have hn := hp.ne'
  unfold entries at hn
  have ht := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  constructor
  · have hq := left_ne_zero_of_mul (right_ne_zero_of_mul hn)
    generalize p.1 = u at *
    unfold Panel at u
    rcases u with _|⟨⟨K,hK⟩,y⟩
    · exact (hq rfl).elim
    simp only [Panel.truth] at hq
    split at hq
    · rename_i he
      subst y
      exact ⟨K,hK,fun i => a ω i.val,by simp [Panel.encode,hK],fun i => ha ω i.val⟩
    exact (hq rfl).elim
  intro i
  cases h : p.2 i with
  | none => exact (ht (prod_eq_zero (mem_univ i) (by rw [h,hv]))).elim
  | some u => exact ⟨u,rfl⟩

variable {B : Source m → Type}
    (V : ∀ i, Space (Option (Row F H P i)))
    (R : ∀ i, Experiment (B i) (Option (Row F H P i)))

def jointSpace := Joint.joint (Panel.space ord read 8) (bundle V)

def experiment :=
  (Experiment.raw ord (Panel.allows 8) read (Panel.encode 8)).parallel (bundleRead R)

theorem read_all (hR : ∀ i, Reads (V i) (R i)) :
    Reads (jointSpace F H ord read V) (experiment F H ord read R) :=
  (panel ord read 8).parallel (Reads.bundle hR)

theorem feasible (ha : ∀ ω p q, ord p q → read p (a ω p) ≤ read q (a ω q))
    (hv : ∀ ω i, Feasible (V i) (v ω i)) (hm : ∀ ω, 0 ≤ mass ω) (ω : Ω) :
    Feasible (jointSpace F H ord read V) (entries F H a v mass ω) := by
  have he := (raw_point ord read 8 (a ω) (ha ω)).pair (Feasible.bundle_prod (v ω) (hv ω))
  exact ⟨fun p => mul_nonneg (hm ω) (he.nonneg p), (jointSpace F H ord read V).smul_mem
    (mass ω) he.eqs⟩

variable (t : Ω → Source m → ℝ) (x : Ω → ∀ i, B i → ℝ)

theorem deterministic (hd : ∀ ω i, (R i).Deterministic (v ω i) (t ω i) (x ω i))
    (hg : ∀ ω i, (R i).Good (v ω i)) (ω : Ω) :
    (experiment F H ord read R).Deterministic (entries F H a v mass ω)
      (mass ω * (∏ i, t ω i)) (Sum.elim (fun q => read q (a ω q)) (Sigma.uncurry (x ω))) := by
  simpa only [one_mul] using! ((Experiment.Deterministic.raw_truth ord read 8 (a ω)).parallel
    (Experiment.Deterministic.bundle (hd ω) (hg ω))).scale (mass ω)

/-- For every list and every nonnegative function on its labels, testing
the function needs only nonnegativity on the compact joint rows. -/
theorem list_test [Fintype Ω] {I : Type} [Fintype I] {q : I → ℕ}
    (hk : ∀ ω j, key (a ω j) = j) (hz : ∀ ω i, v ω i none = 0)
    (ha : ∀ ω p q, ord p q → read p (a ω p) ≤ read q (a ω q))
    (hv : ∀ ω i, Feasible (V i) (v ω i)) (hm : ∀ ω, 0 ≤ mass ω)
    (hR : ∀ i, Reads (V i) (R i))
    (hd : ∀ ω i, (R i).Deterministic (v ω i) (t ω i) (x ω i))
    (T : Thresholds (experiment F H ord read R).ord q)
    (fit : Fits T (experiment F H ord read R).allows)
    (g : Label q → ℝ) (hg : ∀ y, 0 ≤ g y) :
    Signed.Observable (store key F H (entries F H a v mass))
      (fun ω => (mass ω * ∏ i, t ω i) *
        g (T.labelOf (Sum.elim (fun j => read j (a ω j)) (Sigma.uncurry (x ω))))) := by
  intro p hp
  have he := feasible F H ord read a v mass V ha hv hm
  have hn := support key F H a v mass hk hz
  have hh : Signed.Positive p (entries F H a v mass) :=
    fun u => observable key F H _ hn (fun ω => (he ω).nonneg) u p hp
  exact Signed.point_nonneg p _ T hh he (read_all F H ord read V R hR) fit
    (deterministic F H ord read a v mass R t x hd (fun ω i => hR i _ (hv ω i))) g hg

end
end IntervalSums.Upper.NamedKey
