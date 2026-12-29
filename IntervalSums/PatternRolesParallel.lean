/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding every local computation from a single batch

The draw types can vary with the role. Both arguments of a role read
the same drawn addresses. Updating the grid coordinates leaves every
verification coordinate outside their image unchanged.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Comparison.Pivot.Band Labels Labels.Multi
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

section Extend
variable {R S : Type} {D : S → Type*} (f : R ↪ S) (v : ∀ i, D (f i)) (w : ∀ j, D j)

def put (j : S) : D j :=
  if h : ∃ i, f i = j then h.choose_spec ▸ v h.choose else w j

theorem put_at (i : R) : put f v w (f i) = v i := by
  have he : ∃ a, f a = f i := ⟨i,rfl⟩
  rw [put,dif_pos he]
  have aux (a : R) (ha : f a = f i) : (ha ▸ v a : D (f i)) = v i := by
    have heq := f.injective ha
    subst a
    rfl
  exact aux _ he.choose_spec

theorem put_other (j : S) (h : ∀ i, f i ≠ j) : put f v w j = w j :=
  dif_neg (fun e => h _ e.choose_spec)

end Extend

variable {m e n P r h : ℕ} {R Ω J : Type} {L : Layout n m P r e Ω J}

structure Parallel (s : Section L) (roles : R ↪ Role m) (c : Fin 16 ↪ Fin e)
    (k : Distance m) (h : ℕ) where
  active : ∀ j, Active k h (roles j)
  ord : ∀ j a, let z := coordinate c k h (roles j) a
    ∀ x y, (perfect (m-z.2.1.val/2)).leftOf x y → (s.D z.1 z.2).R.ord x y
  allow : ∀ j a, let z := coordinate c k h (roles j) a
    let u := roles j
    ∀ K, K.card ≤ min (q k h u / 2^u.2.2.val) (capacity (q k h u) u.1.val u.2.2.val) →
      (s.D z.1 z.2).R.allows K
  X : R → Type
  I : R → Type
  C : R → Type
  cut : ∀ j, Bool → X j → ℝ
  order : ∀ j, (I j ⊕ C j) ≃ Fin (slots (q k h (roles j)) (roles j).1.val (roles j).2.2.val)

namespace Parallel
variable {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

abbrev One (j : R) :=
  Draw (p.X j) (p.I j) (p.C j) (q k h (roles j)) (roles j).1.val (roles j).2.2.val

abbrev All := ∀ j, p.One j

abbrev Record (j : R) :=
  Draw.PairRecord (p.X j) (p.I j) (p.C j) (q k h (roles j)) (roles j).1.val (roles j).2.2.val

abbrev entry (j : R) (a : Bool) :=
  let z := coordinate c k h (roles j) a
  s.grid z.1 z.2 (grid_at c k h _ (p.active j) a) (p.ord j a) (p.allow j a)
    (p.cut j a) (p.order j)

variable (other : ∀ b i, p.All → s.At b i)

def inputs (b : Fin e) (i : Source m) (y : p.All) : s.At b i :=
  put (D := fun z : Fin e × Source m => s.At z.1 z.2) (paired roles c k h)
    (fun z => p.entry z.1 z.2 (y z.1)) (fun z => other z.1 z.2 y) (b,i)

theorem at_entry (j : R) (a : Bool) (y : p.All) :
    let z := coordinate c k h (roles j) a
    p.inputs other z.1 z.2 y = p.entry j a (y j) :=
  put_at (D := fun z : Fin e × Source m => s.At z.1 z.2) (paired roles c k h)
    (fun z => p.entry z.1 z.2 (y z.1)) (fun z => other z.1 z.2 y) (j,a)

theorem other_kept (b : Fin e) (i : Source m) (y : p.All)
    (h₀ : ∀ j a, coordinate c k h (roles j) a ≠ (b,i)) :
    p.inputs other b i y = other b i y :=
  put_other (D := fun z : Fin e × Source m => s.At z.1 z.2) (paired roles c k h)
    (fun z => p.entry z.1 z.2 (y z.1)) (fun z => other z.1 z.2 y) (b,i)
    (fun z => h₀ z.1 z.2)

private def relabel {K : Type} {ord : K → K → Prop} {allows : Finset K → Prop}
    {A B : Input ord allows} (he : A = B) (y : Label A.q) : Label B.q := he ▸ y

private theorem relabel_truth {K : Type} {ord : K → K → Prop} {allows : Finset K → Prop}
    {A B : Input ord allows} (he : A = B) (x : K → ℝ) :
    relabel he (A.tests.labelOf x) = B.tests.labelOf x := by
  cases he
  rfl

variable (raw : ∀ b, p.All → s.Raw b)

def read (y : p.All) (z : s.Results raw (p.inputs other) y) (j : R) (a : Bool) :
    Lists (q k h (roles j)) (roles j).1.val (roles j).2.2.val →
      Fin (q k h (roles j) / 2^(roles j).2.2.val) :=
  let loc := coordinate c k h (roles j) a
  relabel (p.at_entry other j a y) (z.2 loc.1 loc.2)

abbrev values (j : R) (a : Bool) (ω : Ω) :=
  let loc := coordinate c k h (roles j) a
  (s.D loc.1 loc.2).value ω

def decode (y : p.All) (z : s.Results raw (p.inputs other) y) (j : R) : p.Record j :=
  Draw.pairRecord (p.order j) (y j) (p.read other raw y z j false) (p.read other raw y z j true)

def truth (ω : Ω) (y : p.All) (j : R) : p.Record j :=
  Draw.pairTruth (grid_at c k h _ (p.active j) false) (grid_at c k h _ (p.active j) true)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j false ω)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j true ω)
    (p.cut j false) (p.cut j true) (p.order j) (y j)

theorem correct (ω : Ω) (y : p.All) :
    p.decode other raw y (s.labels raw (p.inputs other) ω y) = p.truth ω y := by
  funext j
  simp only [decode,read,Section.labels,relabel_truth]
  rfl

theorem batch (ω : Ω) (y : p.All) :
    let b := s.together raw (p.inputs other) y
    b.weight ω = s.mass ω ∧
      p.decode other raw y (s.read raw (p.inputs other) y (b.answers ω)) = p.truth ω y := by
  dsimp only
  rw [Section.read_all,p.correct]
  exact ⟨rfl,rfl⟩

end Parallel
end
end IntervalSums.Upper.NamedKey.PatternRoles
