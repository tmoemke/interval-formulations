/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchStart
public import IntervalSums.SourcePoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification across different header classes

The transfer function is fixed before a word and shift are given.
It uses only the source and destination trace formats and the
inclusion of the sets of pivots. To prove that the function succeeds
on an occupied occurrence, we compare the two origins at that sample.
The witnesses selected away from the sample may be unrelated.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e e' P h n r : ℕ} {R V Y Ω Ω' : Type}

namespace Point

variable {k k' : Fin (Full.cap m)}

/-- A change of alphabet can be partial. At a shared header the
heterogeneous equality determines its result uniquely. -/
def convert {A B : Type} (x : A) : Option B :=
  if he : ∃ y : B, HEq x y then some he.choose else none

theorem convert_eq {A B : Type} {x : A} {y : B} (he : HEq x y) :
    convert x = some y := by
  have ha : ∃ z : B, HEq x z := ⟨y,he⟩
  rw [convert,dif_pos ha]
  exact congrArg some (eq_of_heq (ha.choose_spec.symm.trans he))

def smaller (hk : k = k') (s : Origin.Scope k) (t : Origin.Scope k') : Prop := by
  subst k'
  exact t.K ⊆ s.K

variable (A : Origin P Ω k) (B : Origin P Ω' k') (hk : k = k')
    (s : Origin.Scope k) (t : Origin.Scope k')

def read (ht : smaller hk s t) : A.Trace s → Option (B.Trace t) := by
  subst k'
  exact fun z => (A.narrow s t ht z).bind convert

theorem read_scan (ht : smaller hk s t) {ω : Ω} {ω' : Ω'}
    (he : HEq (A.point ω) (B.point ω')) {p p' : Policy} (hp : p = p') :
    read A B hk s t ht (A.scan p s ω) = some (B.scan p' t ω') := by
  subst k'
  subst p'
  simp only [read,Origin.narrow_scan,Option.bind_some]
  exact convert_eq (Origin.scan_eq (eq_of_heq he) p t)

/-- The requesting grid may also use a different header class than
the full source observation. The forecast reads only the latter. -/
def forecast (k' : Fin (Full.cap m)) (hk : k = k') (p : Policy) (z : A.Trace s) :
    Fin (perfect (m-k'.val/2)).size → ℝ := by
  subst k'
  exact Path.forecast (x := ⟨k,A,p⟩) rfl s z

theorem forecast_scan (hs : s.K = univ) {ω : Ω} {ω' : Ω'}
    (he : HEq (A.point ω) (B.point ω')) {p p' : Policy} (hp : p = p') :
    forecast A s k' hk p (A.scan p s ω) = B.vector p' ω' := by
  subst k'
  subst p'
  exact (Path.forecast_actual (x := ⟨k,A,p⟩) rfl s hs ω).trans
    (Origin.vector_eq (eq_of_heq he) p)

end Point

namespace Watch

/-- Only indices, distances and nested sets are used to install the
map. No condition is imposed on the unused parts of either table. -/
structure PointRestriction (d : Watch m e P Ω V) (b : Watch m e' P Ω' Y) where
  fromTuple : Y → V
  distance : ∀ j, (d.slot (fromTuple j)).2.1 = (b.slot j).2.1
  subset : ∀ j, Point.smaller (distance j) (d.scope (fromTuple j)) (b.scope j)

namespace PointRestriction
variable {d : Watch m e P Ω V} {b : Watch m e' P Ω' Y} (f : PointRestriction d b)

def Matches (ω : Ω) (ω' : Ω') :=
  ∀ j, HEq ((d.data (f.fromTuple j)).point ω) ((b.data j).point ω') ∧
    d.policy (f.fromTuple j) = b.policy j

def agrees (z : d.Transcript) (w : b.Transcript) :=
  ∀ j, Point.read (d.data (f.fromTuple j)) (b.data j) (f.distance j)
    (d.scope (f.fromTuple j)) (b.scope j) (f.subset j)
    (z (f.fromTuple j)) = some (w j)

def transfer (z : d.Transcript) : Option b.Transcript :=
  if he : ∃ w, f.agrees z w then some he.choose else none

theorem actual {ω : Ω} {ω' : Ω'} (h : f.Matches ω ω') :
    f.transfer (d.actual ω) = some (b.actual ω') := by
  have he : f.agrees (d.actual ω) (b.actual ω') := fun j =>
    Point.read_scan _ _ _ _ _ (f.subset j) (h j).1 (h j).2
  have ha : ∃ w, f.agrees (d.actual ω) w := ⟨_,he⟩
  rw [transfer,dif_pos ha]
  exact congrArg some (funext fun j => Option.some.inj ((ha.choose_spec j).symm.trans (he j)))

end PointRestriction

variable (d : Watch m e P Ω V) (H : PhysicalHeaders m)
    {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)

theorem shared_point [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0)
    (b : Watch m e' P Ω' Y) (f : d.PointRestriction b) {ω' : Ω'} (he : f.Matches ω ω') :
    f.transfer z = some (b.actual ω') := by
  rw [(d.selected H a c gate header hz).2,f.actual he]

/-- With both incident contexts occupied, the restricted vector
is exactly the transcript chosen on the other side of the port. -/
theorem shared_contexts [NeZero e] [NeZero e'] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0)
    {R' : Type} {h' n' r' : ℕ} {roles' : R' ↪ Role m} {k' : Distance m}
    (b : Watch m e' P Ω' Y) (H' : PhysicalHeaders m)
    (a' : Origins P Ω' roles' k' h') (c' : Fin 16 ↪ Fin e')
    (gate' : Ω' → Prop) (header' : Fin e' → Context n' m P r')
    {w : b.Transcript} {ω' : Ω'} (hw : (b.view H' a' c' gate' header' w).mass ω' ≠ 0)
    (f : d.PointRestriction b) (he : f.Matches ω ω') : f.transfer z = some w := by
  rw [(b.selected H' a' c' gate' header' hw).2]
  exact d.shared_point H a c gate header hz b f he

/-- The requested argument and the supplying verification slot have
the same distance. The slot carries the complete transcript. -/
structure PointAnchorAt (j : R) (b : Bool) where
  read : V
  dist : (d.slot read).2.1 = (gridPath a j b).1
  full : (d.scope read).K = univ

namespace PointAnchorAt

variable {d a} {j : R} {b : Bool} (f : d.PointAnchorAt a j b)

def Matches (ω : Ω) :=
  HEq ((d.data f.read).point ω) ((a.data j b).point ω) ∧ d.policy f.read = a.policy j b

def forecast (z : d.Transcript) :=
  Point.forecast (d.data f.read) (d.scope f.read) _ f.dist (d.policy f.read) (z f.read)

theorem correct {ω : Ω} (he : f.Matches ω) :
    f.forecast (d.actual ω) = (a.data j b).vector (a.policy j b) ω :=
  Point.forecast_scan _ _ _ _ f.full he.1 he.2

theorem grid_value [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0) (he : f.Matches ω) :
    let w := coordinate c k h (roles j) b
    ((d.view H a c gate header z).D w.1 w.2).value ω = f.forecast z := by
  rw [(d.selected H a c gate header hz).2,f.correct he]
  exact a.value c (d.background H) j b (d.actual ω) ω

end PointAnchorAt

variable (X I C : R → Type) (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, (I j ⊕ C j) ≃ Fin (slots (q k h (roles j)) (roles j).1.val (roles j).2.2.val))

theorem tied_point [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0)
    (y : (a.parallel c (d.background H) gate header X I C cut order z).All)
    (j : R) (u : d.PointAnchorAt a j false) (v : d.PointAnchorAt a j true)
    (hu : u.Matches ω) (hv : v.Matches ω) :
    (a.parallel c (d.background H) gate header X I C cut order z).truth ω y j =
      Draw.pairTruth (grid_at c k h _ (a.active j) false) (grid_at c k h _ (a.active j) true)
        (u.forecast z) (v.forecast z) (cut j false) (cut j true) (order j) (y j) := by
  have he := (d.selected H a c gate header hz).2
  subst z
  rw [u.correct hu,v.correct hv]
  exact a.truth c _ _ _ _ _ _ _ _ _ _ _ _

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
