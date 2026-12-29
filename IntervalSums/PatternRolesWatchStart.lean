/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchTransfer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tying a grid to a simultaneous observation

At a target root, an occupied verification context determines the
observed source vectors. The two arguments can use the same observation.
All grids for a pattern can use the same observation as well.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Flow GridFit Finset Anchor.Subdivision.Witness Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m e P h n r : ℕ} {R V Ω : Type}

namespace Path

variable {x y : Path m P Ω}

def forecast (he : x = y) (s : Origin.Scope x.1) (z : x.2.1.Trace s) :
    Fin (perfect (m-y.1.val/2)).size → ℝ := by
  subst y
  exact z.proxyAt x.2.2.α x.2.2.u x.2.1.seed

theorem forecast_actual (he : x = y) (s : Origin.Scope x.1) (hs : s.K = univ) (ω : Ω) :
    forecast he s (x.2.1.scan x.2.2 s ω) = y.2.1.vector y.2.2 ω := by
  subst y
  funext i
  exact (x.2.1.W ω).trace_proxy (x.2.1.hz ω) x.2.2.α x.2.2.u x.2.1.seed
    (perfect_scale _ s.pos) s.room i ((perfect _).subset_kept _ (by rw [hs]; simp))

end Path

namespace Watch

variable (d : Watch m e P Ω V)
    {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)

def gridPath (j : R) (b : Bool) : Path m P Ω :=
  ⟨distance k h (roles j) b,a.data j b,a.policy j b⟩

/-- Only the requested argument needs a matching full observation. -/
structure AnchorAt (j : R) (b : Bool) where
  read : V
  same : d.path read = gridPath a j b
  full : (d.scope read).K = univ

namespace AnchorAt
variable {d a} {j : R} {b : Bool} (f : d.AnchorAt a j b)

def forecast (z : d.Transcript) :=
  Path.forecast f.same (d.scope f.read) (z f.read)

theorem correct (ω : Ω) : f.forecast (d.actual ω) = (a.data j b).vector (a.policy j b) ω :=
  Path.forecast_actual f.same _ f.full ω

variable (H : PhysicalHeaders m)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)

theorem grid_value [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0) :
    let w := coordinate c k h (roles j) b
    ((d.view H a c gate header z).D w.1 w.2).value ω = f.forecast z := by
  rw [(d.selected H a c gate header hz).2,f.correct]
  exact a.value c (d.background H) j b (d.actual ω) ω

end AnchorAt

variable (H : PhysicalHeaders m)
    (c : Fin 16 ↪ Fin e) (gate : Ω → Prop) (header : Fin e → Context n m P r)
    (X I C : R → Type) (cut : ∀ j, Bool → X j → ℝ)
    (order : ∀ j, (I j ⊕ C j) ≃ Fin (slots (q k h (roles j)) (roles j).1.val (roles j).2.2.val))

theorem tied [NeZero e] {z : d.Transcript} {ω : Ω}
    (hz : (d.view H a c gate header z).mass ω ≠ 0)
    (y : (a.parallel c (d.background H) gate header X I C cut order z).All)
    (j : R) (u : d.AnchorAt a j false) (v : d.AnchorAt a j true) :
    (a.parallel c (d.background H) gate header X I C cut order z).truth ω y j =
      Draw.pairTruth (grid_at c k h _ (a.active j) false) (grid_at c k h _ (a.active j) true)
        (u.forecast z) (v.forecast z) (cut j false) (cut j true) (order j) (y j) := by
  have he := (d.selected H a c gate header hz).2
  subst z
  rw [u.correct,v.correct]
  exact a.truth c _ _ _ _ _ _ _ _ _ _ _ _

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles
