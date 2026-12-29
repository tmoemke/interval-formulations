/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramEnumerateSlotList

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordered runtime lists for the layer and frame alphabets
-/
namespace IntervalSums.Signed.Gram
open Upper Upper.NamedKey Upper.NamedKey.GridFit Enumerate
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m M N u e : ℕ} {Q : ℝ}

namespace LayerPlan
variable (p : LayerPlan n m M)

def candidates : List p.Column :=
  letI := p.alphabet
  Flat.elements _

theorem listed (x : p.Column) : x ∈ p.candidates :=
  letI := p.alphabet
  Flat.listed x

theorem nodup : p.candidates.Nodup :=
  letI := p.alphabet
  Flat.nodup _

theorem length : p.candidates.length = Nat.card p.Column :=
  letI := p.alphabet
  Flat.length _

theorem length_le (R : Resources n m M N Q u) :
    p.candidates.length ≤ 2^(1000*2^m + u) :=
  p.length.trans_le (p.layer_bound R)

end LayerPlan

namespace FramePlan
variable (p : FramePlan n m M e)

def candidates : List p.Column :=
  letI := p.alphabet
  Flat.elements _

theorem listed (x : p.Column) : x ∈ p.candidates :=
  letI := p.alphabet
  Flat.listed x

theorem nodup : p.candidates.Nodup :=
  letI := p.alphabet
  Flat.nodup _

theorem length : p.candidates.length = Nat.card p.Column :=
  letI := p.alphabet
  Flat.length _

theorem length_le (R : Resources n m M N Q u) :
    p.candidates.length ≤ 2^(e*(1000*2^m + 2*u)) :=
  p.length.trans_le (p.frame_bound R)

end FramePlan

end IntervalSums.Signed.Gram
