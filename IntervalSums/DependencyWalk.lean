/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Dependency
public import IntervalSums.ComparisonTable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Several adaptive comparisons in one table

Each comparison can use a separate tape and threshold. A request at a
slot depends only on earlier answers of its own walk. Exposing a different
prefix in each walk therefore preserves the required marginal, with no
assumption that the replies on the different walks are independent.
-/

namespace IntervalSums.Comparison.Batch
open Finset Flow Adaptive
noncomputable section
open Classical

variable {ι C : Type} {p T d : ℕ}

def dep (i j : ι × Slot T) := j.1 = i.1 ∧ time j.2 < time i.2

def queries (h : ℕ) (t : ι → Tape p T) (a : ι → Number d)
    (x : ι × Slot T → Reply) (i : ι × Slot T) :=
  script h (t i.1) (a i.1) (fun u => x (i.1,u)) i.2

variable (h : ℕ) (t : ι → Tape p T) (a : ι → Number d)

theorem causal : CausalRel dep (queries h t a) := by
  intro i x y he
  exact script_causal h (t i.1) (a i.1) i.2 _ _ fun j hj => he (i.1,j) ⟨rfl,hj⟩

variable [DecidableEq ι]

def row (s : Finset (ι × Slot T)) (r : ι) := univ.filter (fun u => (r,u) ∈ s)

@[simp] theorem mem_row {s : Finset (ι × Slot T)} {r : ι} {u : Slot T} :
    u ∈ row s r ↔ (r,u) ∈ s := by simp [row]

theorem closed_iff (s : Finset (ι × Slot T)) :
    ClosedRel dep s ↔ ∀ r, Closed time (row s r) := by
  constructor
  · intro hs r i hi j hj
    exact mem_row.mpr (hs _ (mem_row.mp hi) (r,j) ⟨rfl,hj⟩)
  · rintro hc ⟨r,i⟩ hi ⟨r',j⟩ ⟨hr,hj⟩
    change r' = r at hr
    subst r'
    exact mem_row.mp (hc r i (mem_row.mpr hi) j hj)

variable [Fintype ι]

/-- Every row uses the same finite family of requests. This family
does not depend on the comparison values or tapes. -/
def support (ι : Type) [Fintype ι] [DecidableEq ι] (h T : ℕ) :
    Finset (Record (ι × Slot T) (Probe T) Reply) :=
  (univ : Finset (ι → ↥(requests h T))).image fun c i => (c i.1).val i.2

theorem support_card (ι : Type) [Fintype ι] [DecidableEq ι] (h T : ℕ) :
    (support ι h T).card ≤ 2^((36*T+11) * Fintype.card ι) := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, pow_mul]
  exact Nat.pow_le_pow_left (requests_card h T) _

theorem mem_support (s : Finset (ι × Slot T)) (x : ι × Slot T → Reply) :
    record (queries h t a) s x ∈ support ι h T := by
  let c (r : ι) : ↥(requests h T) :=
    ⟨_, script_mem h (t r) (a r) (row s r) (fun u => x (r,u))⟩
  refine mem_image.mpr ⟨c,mem_univ _,?_⟩
  funext i
  simp only [c, record, mem_row, queries, Prod.mk.eta]

variable (W : Table C) (entry : Record (ι × Slot T) (Probe T) Reply → C)
    (hw : Allows W entry (support ι h T))
include hw

theorem read {s : Finset (ι × Slot T)} (hs : ∀ r, Closed time (row s r))
    (x : ι × Slot T → Reply) :
    W.Read (fun y => entry (record (queries h t a) univ y))
      (entry (record (queries h t a) s x)) (completions s x) :=
  read_rel W entry _ hw (causal h t a) (time := fun i => time i.2)
    (fun _ _ hij => hij.2) (mem_support h t a) ((closed_iff s).mpr hs) x

theorem marginal {s : Finset (ι × Slot T)} (hs : ∀ r, Closed time (row s r))
    (x : ι × Slot T → Reply) :
    (∑ y ∈ completions s x, W.mass (entry (record (queries h t a) univ y))) =
      W.mass (entry (record (queries h t a) s x)) :=
  (read h t a W entry hw hs x).total

/-- An edge may retain an arbitrary subfamily of complete walks. -/
theorem subfamily (J : Finset ι) (x : ι × Slot T → Reply) :
    W.Read (fun y => entry (record (queries h t a) univ y))
      (entry (record (queries h t a) (J ×ˢ univ) x)) (completions (J ×ˢ univ) x) := by
  apply read h t a W entry hw _ x
  intro r i hi j _
  simpa only [mem_row, mem_product, mem_univ, and_true] using hi

end
end IntervalSums.Comparison.Batch
