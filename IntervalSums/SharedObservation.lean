/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SourceAssembly
public import IntervalSums.PortSystem

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deterministic information at a shared state

At a fixed seed two samples are indistinguishable to a tuple when
they both use it and give it the same local context. An edge can retain
every test which is constant on each of these classes at every incident
port. The edge symbol records exactly that common information.

This is an existence construction for a rounding sampler. Its symbols
do not index LP variables or inequalities.
-/
namespace IntervalSums.Flow.System
open Classical
noncomputable section

variable {U V Ω : Type}

/-- What one tuple sees, at a fixed comparison seed. -/
structure Observation (G : System U V) (Ω : Type) where
  K : V → Type
  here : Ω → V → Prop
  key : ∀ v, Ω → K v

namespace Observation
variable {G : System U V} (d : Observation G Ω) (u : U)

def common {A : Type} (f : Ω → A) : Prop :=
  ∀ (v : V) (i : Port), G.port v i = some u → ∀ ω ω', d.here ω v → d.here ω' v →
    d.key v ω = d.key v ω' → f ω = f ω'

def agree (ω ω' : Ω) : Prop :=
  ∀ f : Ω → Bool, d.common u f → f ω = f ω'

/-- The state alphabet is finite whenever the set of shifted words is. -/
def token (ω : Ω) : Ω → Bool := fun x => decide (d.agree u ω x)

theorem token_eq_iff (ω ω' : Ω) :
    d.token u ω = d.token u ω' ↔ d.agree u ω ω' := by
  constructor
  · intro h
    have hr : d.agree u ω' ω' := fun _ _ => rfl
    have he := congrFun h ω'
    simpa [token,hr] using he
  intro h
  funext x
  have he : d.agree u ω x ↔ d.agree u ω' x :=
    ⟨fun g f hf => (h f hf).symm.trans (g f hf),fun g f hf => (h f hf).trans (g f hf)⟩
  simp [token,he]

theorem token_common : d.common u (d.token u) := by
  intro v i hi ω ω' hv hv' h
  exact (d.token_eq_iff u ω ω').mpr fun _ hf => hf v i hi ω ω' hv hv' h

theorem retained {A : Type} {f : Ω → A} (hf : d.common u f) {ω ω' : Ω}
    (h : d.token u ω = d.token u ω') : f ω = f ω' := by
  have he := (d.token_eq_iff u ω ω').mp h (fun x => decide (f x = f ω')) (by
    intro v i hi x y hx hy he
    exact congrArg (fun a => decide (a = f ω')) (hf v i hi x y hx hy he))
  simpa using he

def tag (v : V) (j : d.K v) (i : Port) : Ω → Bool :=
  if h : ∃ ω, d.here ω v ∧ d.key v ω = j then
    (G.port v i).elim (fun _ => false) (fun s => d.token s h.choose)
  else fun _ => false

theorem tag_at (v : V) (i : Port) (hi : G.port v i = some u)
    (ω : Ω) (hv : d.here ω v) : d.tag v (d.key v ω) i = d.token u ω := by
  have h : ∃ x, d.here x v ∧ d.key v x = d.key v ω := ⟨ω,hv,rfl⟩
  rw [tag,dif_pos h,hi,Option.elim_some]
  exact d.token_common u v i hi h.choose ω h.choose_spec.1 hv h.choose_spec.2

/-- Agreement at a joined state propagates every portwise invariant.
The witnessing samples on its two sides may be different. -/
theorem join {A : Type} {f : Ω → A} (hf : d.common u f)
    {v v' : V} {i i' : Port} (hi : G.port v i = some u) (hi' : G.port v' i' = some u)
    {ω ω' : Ω} (hv : d.here ω v) (hv' : d.here ω' v')
    (h : d.tag v (d.key v ω) i = d.tag v' (d.key v' ω') i') :
    f ω = f ω' := by
  rw [d.tag_at u v i hi ω hv,d.tag_at u v' i' hi' ω' hv'] at h
  exact d.retained u hf h

end Observation
end
end IntervalSums.Flow.System
