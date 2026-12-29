/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldBranches

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The supplemental columns of a request -/
namespace IntervalSums.Machine.GramLP.Request
open Signed.Gram TurnRead.Physical TurnRead.Physical.Build TurnRead.Physical.Direct
noncomputable section

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n) [Fintype I] [Nonempty I]
    (hμ : ∀ j, 0 ≤ p.μ j)

theorem coords (w : Bool) : ∀ h i, (p.d.coords p.ε p.qs w h i : ℝ) =
    (heights p.P p.model p.μ hμ w).T h i :=
  p.d.coords_eq p.ε p.qs (p.d.matches p.ε p.qs p.hn p.he p.h1) hμ w

def localSup (w : Bool) (M : ℕ) : Extra p.m M p.P p.model p.μ hμ w → Test p.Tuple :=
  localExtra p.P p.model p.μ hμ w p.m M p.F (p.d.level p.ε p.qs) p.d.endpoints
    (p.d.coords p.ε p.qs w) (p.coords hμ w)

def codedSup (M : ℕ) : CompressedExtra p.P p.model p.μ hμ p.m M → Test p.Tuple :=
  codedExtra p.P p.model p.μ hμ p.m M p.F (p.d.level p.ε p.qs) p.d.endpoints
    (p.d.coords p.ε p.qs false) (p.coords hμ false)

end
end IntervalSums.Machine.GramLP.Request
