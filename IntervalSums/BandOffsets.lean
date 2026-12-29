/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandDescriptors
public import IntervalSums.AnchorSublist

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering a cell name from its path and offsets

A fixed header interprets a path. Refined cells need two offsets from
the selected index. Unrefined marks use singleton index blocks, so a
flag suffices even for many marks sharing the same geometric leaf.
-/
namespace IntervalSums.Comparison.Pivot.Band.Cells
open Classical Finset Anchor Search
noncomputable section

variable {Z : Type} {m d D : ℕ} {G : Cells Z m d}

structure Naming (G : Cells Z m d) (D : ℕ) where
  path : Z → List Bool
  refined : Z → Bool
  small : ∀ c, refined c = true → G.n c ≤ D^4
  single : ∀ c, refined c = false → G.n c = 1
  identify : ∀ c e, path c = path e → refined c = refined e →
    G.first c = G.first e → G.n c = G.n e → c = e

namespace Naming
variable (N : G.Naming D)

def offset (i : ℕ) (c : Z) (h : G.contains c i) : Offset D :=
  if hr : N.refined c = true then
    have := N.small c hr
    have := G.pos c
    some (⟨i - G.first c, by unfold contains at h; omega⟩,
      ⟨G.first c + G.n c - 1 - i, by unfold contains at h; omega⟩)
  else none

theorem recover {i : ℕ} {c e : Z} (hc : G.contains c i) (he : G.contains e i)
    (hp : N.path c = N.path e) (ho : N.offset i c hc = N.offset i e he) : c = e := by
  cases h : N.refined c <;> cases h' : N.refined e <;> simp [offset,h,h'] at ho
  · have hs := N.single c h
    have ht := N.single e h'
    unfold contains at hc he
    exact N.identify c e hp (h.trans h'.symm) (by omega) (by omega)
  · unfold contains at hc he
    exact N.identify c e hp (h.trans h'.symm) (by omega) (by omega)

end Naming
end
end IntervalSums.Comparison.Pivot.Band.Cells
