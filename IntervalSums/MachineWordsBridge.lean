/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsReward
public import IntervalSums.MachinePathCounter
public import IntervalSums.MachineDyadicGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relating the binary preprocessing to the signed counter graph

The semantic plan uses parameters specified over the reals. The machine
computes its rank and every table from binary rationals. A single bound on
the number of expanded states suffices for both constructions.
-/

namespace IntervalSums.Machine.Words.Bridge
open CutConstruct CutGraph CutParameters Dyadic Path.Counter

theorem rank_eq (C I : Type) [Fintype C] [Fintype I] (u : ℕ) (ε : ℚ) :
    rank C I (height u) (resolution ε) ε =
      CutSize.signedWidth (Fintype.card I) (Fintype.card C) u ε := by
  rw [CutSize.signedWidth, CutDyadic.height_eq, CutDyadic.resolution_eq]
  rfl

section
variable {Y C I D A G : Type} {n : ℕ} [Fintype C] [Fintype I] [Fintype D]
    [DecidableEq I] {Z : Problem G C I D n} {X : Data Y C I D A n}
    {label : D → G → A}

theorem tables_eq (hz : Z.Models X label) (ε : ℚ) :
    lists (X.build ε) (Z.prepare (X.g n) ε) ε = Dyadic.tables Z X.g ε := by
  have hr := Z.represents X label hz ε
  unfold lists Dyadic.tables
  dsimp only
  rw [hr.left,hr.right,hr.levels,hr.res,CutDyadic.height_eq]
  rfl

theorem length (ε : ℚ) (c : C) (j : ℕ) :
    (lists (X.build ε) (Z.prepare (X.g n) ε) ε c j).length =
      2^rank C I (height (X.g n)) (resolution ε) ε := by
  unfold lists CutConstruct.generate
  rw [CutTables.length_tables]
  rfl

end

end IntervalSums.Machine.Words.Bridge
