/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramParams
public import IntervalSums.MachineScalarRawGraph
public import IntervalSums.GramInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Original input of the common scalar formulation

The calculation uses the same graph, scales, contributions and score
descriptions as the optimization problem. Its two cost fields are fixed
at zero. Every query has a mass and both endpoint positions, even if
there is no score attached to it.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram

structure Request (S A I Z : Type) (n : Nat) where
  P : Instance n A S I Z
  μ : I → ℝ
  d : Signed.Gram.Input P μ
  ε : ℚ
  power : Parameters.Power
  ss : Enumerate.Input S
  aa : Enumerate.Input A
  qs : Enumerate.Input I
  zs : Enumerate.Input Z
  sk : S → Tape
  ak : A → Tape
  key : I → Tape
  code : Z → Tape
  sk_inj : Function.Injective sk
  ak_inj : Function.Injective ak
  key_inj : Function.Injective key
  hn : 0 < n
  he : 0 < ε
  h1 : ε ≤ 1

namespace Request
variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)

def base : ScalarRaw.Request S A I Z n :=
  ⟨p.P,p.d.toData,p.ε,fun _ => 0,fun _ _ => 0,p.ss,p.aa,p.qs,p.zs,
    p.sk,p.ak,p.key,p.code,p.sk_inj,p.ak_inj,p.key_inj,p.hn,p.he,p.h1⟩

def row (v : I) := Frame.encode (ratField (p.d.mass v))
  (Frame.encode (field (p.d.endpoints (v,false))) (field (p.d.endpoints (v,true))))

noncomputable def input :=
  Frame.encode (ratField (exponent p.power)) (Frame.encode (table p.row p.qs.data) p.base.input)

end Request

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}

def Evaluates (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) :=
  ScalarRaw.Evaluates (fun i => (p i).base)

theorem base_pt (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => (p i).base.input) := h.right.right

theorem inverse (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ratField (1/(p i).ε)) :=
  (PT.const h.input (ratField 1)).divRat (ScalarRaw.accuracy (base_pt h))

theorem memory (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Upper.NamedKey.GridFit.Size.memory (Parameters.depth 17 (1/(p i).ε)))) :=
  memory_pt (depth_pt 17 (inverse h))

theorem localOrder (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Parameters.order (p i).power (n i) (1/(p i).ε))) :=
  order_pt h.left (ScalarRaw.horizon (base_pt h)) (inverse h)

theorem codedOrder (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => ticks (Parameters.order .infty (n i) (1/(p i).ε))) :=
  order_pt (p := fun _ => .infty) (PT.const h.input _) (ScalarRaw.horizon (base_pt h)) (inverse h)

theorem useLocal (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => [Parameters.useLocal (p i).power (n i) (1/(p i).ε)]) :=
  local_pt h.left (ScalarRaw.horizon (base_pt h)) (inverse h)

theorem useMass (h : PT R x (fun i => (p i).input)) :
    PT R x (fun i => [Parameters.useMass (p i).power (n i) (1/(p i).ε)]) :=
  mass_pt h.left (ScalarRaw.horizon (base_pt h)) (inverse h)

end IntervalSums.Machine.GramLP
