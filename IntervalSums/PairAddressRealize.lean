/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAddressSplit

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A paired list experiment on an occupied decorated split

For the common state law it suffices to give the verification data at
each state. The proof of the address marginals uses the ordinary cut
and level equations. For a single occupied tuple the three verification
records can also be supplied directly, as the ports are distinct.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairAddress
open Classical Flow Flow.System Layout Draw Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n H d : ℕ} {A S J D X B F : Type} {P : Instance n A S J D}
    {Y : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {w : Tuple P Y δ H d W} {s a b : State n H d S B}
    {x : Flow.Tree (Tuple P Y δ H d W)}

theorem incident_eq (hk : kids w = .split a b)
    {i : Port} {u : State n H d S B} (hi : (grammar P Y δ H d W).port w i = some u) :
    incident (src w).1 a.1 b.1 i = u.1 := by
  cases i <;> simp [System.port,grammar,hk] at hi <;> exact congrArg Prod.fst hi

/-- Extend local port data to all states. Only values on incident states
are used in this tuple's realization. -/
def extend (w : Tuple P Y δ H d W) (f : Port → F) (u : State n H d S B) : F :=
  if h : ∃ i, (grammar P Y δ H d W).port w i = some u then f h.choose else f .source

variable [DecidableEq (Tuple P Y δ H d W)]
    (hx : (grammar P Y δ H d W).Valid s x) (hw : 0 < x.count w)
    (hk : kids w = .split a b)

include hx hw in
theorem extend_eq (f : Port → F) (i : Port) (u : State n H d S B)
    (hi : (grammar P Y δ H d W).port w i = some u) : extend w f u = f i := by
  have he : ∃ j, (grammar P Y δ H d W).port w j = some u := ⟨i,hi⟩
  rw [extend,dif_pos he, PatternRoles.Schedule.distinct_ports hx hw he.choose_spec hi]

variable {m q t l : ℕ} {I C : Type} (R : PairAddress P X)
    [Fintype D] [Fintype X] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (f : Port → F) (ht : t+1 ≤ m)
    (tag : State n H d S B → F)
    (htags : ∀ i u, (grammar P Y δ H d W).port w i = some u → tag u = f i)

include hk htags in
omit [DecidableEq (Tuple P Y δ H d W)] in
theorem agree (e : Split (src w).1 a.1 b.1)
    (o : (I ⊕ C) ≃ Fin (slots q t l)) (code : X → PairMarked X q l)
    (i : Port) (u : State n H d S B) (hi : (grammar P Y δ H d W).port w i = some u)
    (g : Wire F X m q l → ℝ) :
    ((Wire.store f ht o).report (R.names (src w).1 b.1) (R.children (src w).1 b.1)
      code i).avg g = (R.wire ((src w).1.level.val+t) tag code u).avg g := by
  refine (R.report e f ht o code i g).trans ?_
  rw [← htags i u hi,incident_eq hk hi]
  rfl

variable {k r e : ℕ} {Ω K M : Type} {L : Layout n m k r e Ω K}
    [Fintype F] [∀ j, Nonempty (I ↪ Child q t l j)]
    (p : PairInputs L X I C q t l) (ω : Ω) (pack : PairRecord X I C q t l → M)

/-- The verification tags can be fixed globally, shared by every tuple
meeting a given state. The address and slot laws require no further
agreement hypotheses. -/
def realize (geometry : Split (src w).1 a.1 b.1) :=
  p.realize ω (R.names (src w).1 b.1) (R.children (src w).1 b.1)
    (R.names_normal geometry) (R.children_normal _ _) (Wire.store f ht p.u)
    (grammar P Y δ H d W) w pack
    (R.wire ((src w).1.level.val+t) tag (p.code ω))
    (R.wire_normal _ _ _) (R.agree hk f ht tag htags geometry p.u (p.code ω))

/-- At one occupied split the port data extend automatically. -/
def realizeAt :=
  R.realize hk f ht (extend w f) (extend_eq hx hw f) p ω pack (split_of_valid hx hw hk)

end
end IntervalSums.Upper.NamedKey.GridFit.PairAddress
