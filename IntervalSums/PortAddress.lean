/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReservedPorts
public import IntervalSums.ReservedDraw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Address sampling in grammar port order

The two sublists of a split are separated at its physical pivot.
A unary rule always passes its entire interval to the first port,
also when the geometrical child is on the right. At a leaf this same
convention supplies a normalized internal draw without a child request.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System GridFit
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {u : State n H D S B}

def portMid (v : Tuple P X δ H D W) :=
  match kids v with
  | .split _ _ => pivotAt v
  | _ => (src v).1.hi.val + 1

def portLo (v : Tuple P X δ H D W) : Port → ℕ
  | .source | .left => (src v).1.lo.val
  | .right => portMid v

def portHi (v : Tuple P X δ H D W) : Port → ℕ
  | .source | .right => (src v).1.hi.val + 1
  | .left => portMid v

theorem port_interval (v : Tuple P X δ H D W) (i : Port)
    (hi : (grammar P X δ H D W).port v i = some u) (hl : u.2 ≠ none) :
    portLo v i = u.1.lo.val ∧ portHi v i = u.1.hi.val + 1 := by
  by_cases e : i = .source
  · subst i
    have hu : src v = u := Option.some.inj hi
    subst u
    exact ⟨rfl,rfl⟩
  obtain ⟨⟨⟨⟨s,a,b⟩,hr⟩,z,p,q⟩,he⟩ := v
  change Ordinary.Rule _ _ _ s a b at hr
  change Extra W s a b z p q at he
  cases hr with
  | stop => cases i <;> contradiction
  | step =>
    cases he
    cases i
    · contradiction
    · cases hi
      exact (hl rfl).elim
    · cases hi
  | left w h l r | right w h l r =>
    cases i
    · contradiction
    · cases hi
      simp [portLo,portHi,portMid,Decorated.kids,Decorated.pair,Ordinary.src,l,r]
    · cases hi
  | split t a x y h h' l r j j' =>
    cases i
    · contradiction
    · cases hi
      simp [portLo,portHi,portMid,Decorated.kids,Decorated.pair,pivotAt,Ordinary.src,l,j,h]
    · cases hi
      simp [portLo,portHi,portMid,Decorated.kids,Decorated.pair,pivotAt,Ordinary.src,r,j',h]

theorem Occurs.port_bounds [DecidableEq (Tuple P X δ H D W)] {v : Tuple P X δ H D W}
    (hv : Occurs v) :
    (src v).1.lo.val ≤ portMid v ∧ portMid v ≤ (src v).1.hi.val + 1 := by
  unfold portMid
  split
  · exact hv.pivot
  · exact ⟨Nat.le_succ_of_le hv.span,le_rfl⟩

namespace Schedule
variable (d : Schedule P H D m B) (v : Tuple P X δ H D W) (j : Role m) [Fintype Z]

def portμ : Law Bool :=
  (d.group (src v) j).μ (src v).1.lo.val (portMid v) ((src v).1.hi.val+1)

def portν : Bool → Law (Option Z) :=
  (d.group (src v) j).v (src v).1.lo.val (portMid v) ((src v).1.hi.val+1)

def portGate (i : Port) : Bool :=
  decide (0 < (d.group (src v) j).total (portLo v i) (portHi v i))

theorem portν_normal (b : Bool) : (d.portν v j b).Normal :=
  (d.group (src v) j).v_normal _ _ _ b

theorem port_gate_iff (i : Port) :
    d.portGate v j i = true ↔ 0 < (d.group (src v) j).total (portLo v i) (portHi v i) :=
  decide_eq_true_iff

theorem port_gate (i : Port) (hi : (grammar P X δ H D W).port v i = some u)
    (hl : u.2 ≠ none) :
    d.portGate v j i = decide (0 < (d.group (src v) j).total u.1.lo.val (u.1.hi.val+1)) := by
  obtain ⟨hl,hr⟩ := port_interval v i hi hl
  rw [portGate,hl,hr]

theorem port_gate_source :
    d.portGate v j .source = decide (0 < d.total (src v) j) := rfl

theorem port_outgoing (b : Bool) (hi : (grammar P X δ H D W).port v (Wire.side b) = some u)
    (hl : u.2 ≠ none) :
    d.portν v j b = (d.group (src v) j).law u.1.lo.val (u.1.hi.val+1) := by
  obtain ⟨hl,hr⟩ := port_interval v (Wire.side b) hi hl
  rw [← hl,← hr]
  cases b <;> rfl

theorem port_outgoing_iid (b : Bool) (hi : (grammar P X δ H D W).port v (Wire.side b) = some u)
    (hl : u.2 ≠ none) {R Y : Type} [Fintype R] [DecidableEq R]
    (code : Option Z → Y) (f : (R → Y) → ℝ) :
    (((d.portν v j b).map code).iid R).avg f =
      ((((d.group (src v) j).law u.1.lo.val (u.1.hi.val+1)).map code).iid R).avg f := by
  rw [d.port_outgoing v j b hi hl]

theorem port_gate_live (i : Port) (hi : (grammar P X δ H D W).port v i = some u)
    (hl : u.2 ≠ none) {d' : Schedule P H D m B} {j' : Role m}
    (ha : Active (d'.distances u) u.1.level.val j')
    (hg : d.group (src v) j = d'.group u j') :
    d.portGate v j i = true ↔ d'.live u j' := by
  rw [d.port_gate v j i hi hl,hg,decide_eq_true_iff,d'.live_iff]
  exact ⟨fun h => ⟨ha,hl,h⟩,fun h => h.2.2⟩

variable [DecidableEq (Tuple P X δ H D W)] (hv : Occurs v)
include hv

theorem portμ_normal : (d.portμ v j).Normal :=
  (d.group (src v) j).μ_normal _ _ _ hv.port_bounds.1 hv.port_bounds.2

theorem port_bind_avg (f : Option Z → ℝ) :
    ((d.portμ v j).bind (d.portν v j)).avg f = (d.address (src v) j).avg f :=
  (d.group (src v) j).bind_avg _ _ _ hv.port_bounds.1 hv.port_bounds.2 f

theorem port_incoming {R Y : Type} [Fintype R] [DecidableEq R]
    (code : Option Z → Y) (f : (R → Y) → ℝ) :
    ((((d.portμ v j).bind (d.portν v j)).map code).iid R).avg f =
      (((d.address (src v) j).map code).iid R).avg f :=
  (d.group (src v) j).bind_iid _ _ _ hv.port_bounds.1 hv.port_bounds.2 code f

end Schedule

theorem port_depth_le (i : Port) (j : Role m) : j.1.val + portStep i ≤ m+1 := by
  have h := j.1.isLt
  cases i <;> simp only [portStep] <;> omega

namespace Installation
variable {e M r : ℕ} {Ω : Type} [Fintype Z] [DecidableEq (Tuple P X δ H D W)]
    (L : Installation n m M r e Ω (Tuple P X δ H D W))
    (x : Ω → Flow.Tree (Tuple P X δ H D W)) (v : Tuple P X δ H D W) (w : Context n m M r)
    (cut : (L.sites v w).R → Bool → Option Z → ℝ)
    (z : (L.sites v w).watch.Transcript) (ω : Ω) (j : (L.sites v w).R)
    (d : Schedule P H D m B) (hv : Occurs v)

include hv in
/-- Uniform description of the list at any labeled incident state.
The endpoint and the local header determine its interval and marks. -/
theorem port_report (i : Port) (hi : (grammar P X δ H D W).port v i = some u)
    (hl : u.2 ≠ none) (f : Envelope m (Option Z) → ℝ) :
    let s := L.sites v w
    let a := s.roles j
    let g := d.group (src v) a
    ((L.reservedStore x v w cut z j (d.portGate v a)).report (d.portμ v a) (d.portν v a)
      ((L.reservedDraw x v w cut z).code ω j) i).avg f =
      (Envelope.law (common_le s.distance s.h a) (Nat.le_of_lt_succ a.2.2.isLt)
        (port_depth_le i a) (decide (0 < g.total u.1.lo.val (u.1.hi.val+1)))
        (g.law u.1.lo.val (u.1.hi.val+1)) (s.marked cut ω j)).avg f := by
  intro s a g
  have hν := d.portν_normal v a
  have hg := d.port_gate v a i hi hl
  cases i with
  | source =>
    have hu : src v = u := Option.some.inj hi
    subst u
    exact (L.reserved_incoming x v w cut z ω j (d.portGate v a) _ _
      (d.portμ_normal v a hv) hν f).trans
      (Envelope.congr rfl rfl rfl hg (d.port_bind_avg v a hv) (fun _ => HEq.rfl) f)
  | left =>
    exact (L.reserved_outgoing x v w cut z ω j (d.portGate v a) (d.portμ v a) _
      false hν f).trans
      (Envelope.congr rfl rfl rfl hg (fun _ => by rw [d.port_outgoing v a false hi hl])
        (fun _ => HEq.rfl) f)
  | right =>
    exact (L.reserved_outgoing x v w cut z ω j (d.portGate v a) (d.portμ v a) _
      true hν f).trans
      (Envelope.congr rfl rfl rfl hg (fun _ => by rw [d.port_outgoing v a true hi hl])
        (fun _ => HEq.rfl) f)

end Installation
end
end IntervalSums.Upper.NamedKey.PatternRoles
