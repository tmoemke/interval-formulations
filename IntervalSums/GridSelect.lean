/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnInstallation
public import IntervalSums.GridDecoded
public import IntervalSums.GridGroup
public import IntervalSums.CertifiedPolicy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Choosing both sources from local endpoint cells

The four possibilities are the local and adjacent source in each
direction. A missing distance record disables the neighbor.
Resolution one is discarded. The test only uses the two headers in
the given direction, the height, the remembered turns and the anchor.
-/
namespace IntervalSums.RankData.Cuts
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Boundaries := Option (Anchor.Cell × Anchor.Cell)
abbrev Offers (m : ℕ) := Fin (m+1) → Bool → Bool → Boundaries

def certifies (T : ℕ → ℝ) (b : Boundaries) (t : ℕ) :=
  ∃ c, b = some c ∧ Anchor.Certified T c.1 c.2 t

variable {n H D m : ℕ} {S A B I Z : Type} [Fintype I] (d : Heights n I H)
  (u : ℕ) (k : Distance m) (F : Offers m)

def offset (m u h : ℕ) : Fin (m+1) := ⟨min (h-u) m, by omega⟩

theorem offset_height (j : Role m) : offset m u (height u j) = j.1 := by
  apply Fin.ext
  exact (congrArg (fun t => min t m) (Nat.add_sub_cancel_left u j.1.val)).trans
    (min_eq_left (Nat.le_of_lt_succ j.1.isLt))

def decideSide (h : ℕ) (a : Bool) (t : ℕ) : Option Bool :=
  if 0 < m ∧ certifies (d.T h) (F (offset m u h) a false) t then some false
  else if 0 < (k h a).val ∧ (k h a).val / 2 < m ∧
    certifies (d.T h) (F (offset m u h) a true) t then some true
  else none

theorem chosen {h t : ℕ} {a b : Bool} (he : decideSide d u k F h a t = some b) :
    certifies (d.T h) (F (offset m u h) a b) t ∧
      (if b then 0 < (k h a).val ∧ (k h a).val / 2 < m else 0 < m) := by
  unfold decideSide at he
  split at he
  · rename_i h₀
    cases he
    exact ⟨h₀.2,h₀.1⟩
  split at he
  · rename_i h₁
    cases he
    exact ⟨h₁.2.2,h₁.1,h₁.2.1⟩
  contradiction

variable (P : Instance n A S I Z) (weight : Z → ℝ)
  (K : State n H D S B → Distance m) (v : State n H D S B)

def schedule : Schedule P H D m B where
  levels := d.levels
  weight := weight
  pattern z a := decideSide d v.1.level.val (K v) F (level P d.levels z) a
    (d.anchor ((P.addr z).index,a))
  distances := K

theorem same_pattern (F' : Offers m) (v' : State n H D S B)
    (hu : v'.1.level.val = v.1.level.val + 1)
    (hk : Agrees (K v) (K v') v.1.level.val)
    (j : Linked m) (hs : F' (parent j).1 = F j.val.1)
    (z : Z) (hz : level P d.levels z = height v.1.level.val j.val) :
    (schedule d F' P weight K v').pattern z = (schedule d F P weight K v).pattern z := by
  have hh : height v'.1.level.val (parent j) = height v.1.level.val j.val := by
    rw [hu,height_parent]
  have hd := hk (height v.1.level.val j.val) (Nat.lt_add_of_pos_right j.property)
    (Nat.add_le_add_left (Nat.le_of_lt_succ j.val.1.isLt) _)
  have he : offset m v'.1.level.val (height v.1.level.val j.val) = (parent j).1 := by
    rw [← hh,offset_height]
  funext a
  change decideSide d v'.1.level.val (K v') F' (level P d.levels z) a _ =
    decideSide d v.1.level.val (K v) F (level P d.levels z) a _
  rw [decideSide,decideSide,hz,he,offset_height,hs,hd]

end
end IntervalSums.RankData.Cuts
