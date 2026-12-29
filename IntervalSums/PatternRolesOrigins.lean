/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesMerge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing all physical grid sources at once

For each paired computation, the two assigned origins supply the
subdivision, headers and seed. The same origin may be used repeatedly.
Padding a one-sided computation uses a spare distance-zero origin.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Labels.Multi Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e P h : ℕ} {R Ω Z : Type}

structure Origins (P : ℕ) (Ω : Type) (roles : R ↪ Role m) (k : Distance m) (h : ℕ) where
  active : ∀ j, Active k h (roles j)
  data : ∀ j a, Origin P Ω (distance k h (roles j) a)
  policy : R → Bool → Policy

namespace Origins
variable {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) (background : Fin e → Layer m P Ω Z)

def single (j : R × Bool) : Layer m P Ω Z :=
  (a.data j.1 j.2).grid (a.policy j.1 j.2)
    (a.active j.1).1 (a.active j.1).2.le (upper k h (roles j.1) j.2)

theorem single_fits (j : R × Bool) :
    ((a.single (Z := Z) j).atCell (paired roles c k h j).2).Fits
      (q k h (roles j.1)) (roles j.1).1.val (roles j.1).2.2.val :=
  (a.data j.1 j.2).fits (a.policy j.1 j.2)
    (a.active j.1).1 (a.active j.1).2.le (upper k h (roles j.1) j.2)

theorem single_value (j : R × Bool) (z : Z) (ω : Ω) :
    (((a.single j).atCell (paired roles c k h j).2).read z).value ω =
      (a.data j.1 j.2).vector (a.policy j.1 j.2) ω :=
  (a.data j.1 j.2).grid_value (a.policy j.1 j.2)
    (a.active j.1).1 (a.active j.1).2.le (upper k h (roles j.1) j.2) z ω

theorem single_weight (j : R × Bool) (z : Z) (ω : Ω) :
    (((a.single j).atCell (paired roles c k h j).2).read z).weight ω = 1 := by
  let B := (a.data j.1 j.2).gridCell (Z := Z) (a.policy j.1 j.2)
    (a.active j.1).1 (a.active j.1).2.le (upper k h (roles j.1) j.2)
  exact (congrArg (fun cell => (cell.read z).weight ω) (Layer.single_at B)).trans rfl

def packed : Fin e → Layer m P Ω Z :=
  fill (paired roles c k h) a.single background

theorem fits (j : R) (b : Bool) :
    let w := coordinate c k h (roles j) b
    ((a.packed c background w.1).atCell w.2).Fits
      (q k h (roles j)) (roles j).1.val (roles j).2.2.val :=
  fill_fits (paired roles c k h) a.single background (j,b) (a.single_fits c (j,b))

theorem value (j : R) (b : Bool) (z : Z) (ω : Ω) :
    let w := coordinate c k h (roles j) b
    (((a.packed c background w.1).atCell w.2).read z).value ω =
      (a.data j b).vector (a.policy j b) ω := by
  exact (congrFun (fill_value (paired roles c k h) a.single background (j,b) z) ω).trans
    (a.single_value c (j,b) z ω)

theorem weight
    (hb : ∀ j z ω, let w := paired roles c k h j
      (((background w.1).atCell w.2).read z).weight ω = 1)
    (b : Fin e) (z : Z) (ω : Ω) :
    (a.packed c background b).weight z ω = (background b).weight z ω :=
  fill_weight (paired roles c k h) a.single background (a.single_weight c) hb b z ω

/-- A background with no verification occurrences. -/
def blank (H : PhysicalHeaders m) (_ : Fin e) : Layer m P Ω Z :=
  ⟨H,CellRead.blank H⟩

theorem blank_mass (H : PhysicalHeaders m) (b : Fin e) (z : Z) (ω : Ω) :
    (a.packed c (blank H) b).weight z ω = 1 := by
  rw [a.weight c (blank H) (fun _ _ _ => rfl)]
  exact Finset.prod_eq_one (fun _ _ => rfl)

variable {n r : ℕ} (gate : Ω → Prop) (header : Fin e → Context n m P r)
    (X I C : R → Type) (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, (I j ⊕ C j) ≃ Fin (slots (q k h (roles j)) (roles j).1.val (roles j).2.2.val))

def parallel (z : Z) :
    Parallel (Layer.view gate (a.packed c background) header z) roles c k h :=
  layers gate _ header roles c k a.active (a.fits c background) X I C cut order z

theorem mass [NeZero e]
    (hb : ∀ j z ω, let w := paired roles c k h j
      (((background w.1).atCell w.2).read z).weight ω = 1)
    (z : Z) (ω : Ω) : (Layer.view gate (a.packed c background) header z).mass ω =
      if gate ω then ∏ b, (background b).weight z ω else 0 := by
  rw [Layer.view_mass]
  simp_rw [a.weight c background hb]

theorem truth (z : Z) (ω : Ω) (y : (a.parallel c background gate header X I C cut order z).All)
    (j : R) :
    (a.parallel c background gate header X I C cut order z).truth ω y j =
      Draw.pairTruth (grid_at c k h _ (a.active j) false) (grid_at c k h _ (a.active j) true)
        ((a.data j false).vector (a.policy j false) ω)
        ((a.data j true).vector (a.policy j true) ω)
        (cut j false) (cut j true) (order j) (y j) := by
  have he (b : Bool) : Parallel.values
      (s := Layer.view gate (a.packed c background) header z) (roles := roles)
      (c := c) (k := k) (h := h) j b ω = (a.data j b).vector (a.policy j b) ω :=
    a.value c background j b z ω
  rw [Parallel.truth,he,he]
  rfl

end Origins
end
end IntervalSums.Upper.NamedKey.PatternRoles
