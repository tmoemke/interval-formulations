/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFamilyBound
public import IntervalSums.UniformKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Testing a recoded layout against the fixed endpoint table

Only occupied tuples impose conditions on the frame and the decoded
header. The table itself contains neither a weight vector nor a
selected endpoint seed.
-/
namespace IntervalSums.Upper.Uniform
open Classical Signed NamedKey NamedKey.GridFit NamedKey.ExpandedPositions
  TurnRead.Physical.Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m n P e H : ℕ} {Ω V I : Type} [DecidableEq V]
    (F : GridFit.Family m P e Ω V (Skeleton n m e)) (x : Ω → Flow.Tree V)
    (ref : V → Fin e → Source m → ℝ) (key : V → Ω → FullKey n m P e)

def key_table : Ω → Table F → ℝ :=
  F.table x (zero_lt_one.trans (scale_gt n m)) (scale n m)
    (fun v _ ω => points (ref v) (key v ω))

theorem key_nonneg (ω : Ω) (c : Table F) : 0 ≤ key_table F x ref key ω c :=
  F.table_nonneg x _ _ _ _ _

theorem key_observable [Fintype Ω] [NeZero e] [Fintype I]
    (level : V → Fin e → Source m → ℕ)
    (D : Heights n I H) (α : I → ℝ) (s : Site.CoverSeed n m)
    (d : CatalogueData n m P (ExpandedPositions.width e m) e Ω V)
    (ha : F.Agrees x d) (hb : ∀ v w b, d.raw v w b = .blank)
    (hk : ∀ v ω, 0 < (x ω).count v → F.code v ω = skeleton (key v ω))
    (hd : ∀ v ω, 0 < (x ω).count v →
      d.choose ω v = newKey (level v) (ref v) D α s (key v ω))
    (z : (d.layout x).Column) :
    Observable (key_table F x ref key) (fun ω => (d.layout x).records ω z) := by
  apply F.joint x d ha hb (fun v _ ω => points (ref v) (key v ω)) (fun _ _ => s)
    (fun v => thresholds (level v) (ref v) D α)
    (fun v k b => (thresholds_count (level v) (ref v) D α k b).le) _ z
  intro v k ω ξ hω hξ he
  rw [hd v ω hω.1,hd v ξ hξ.1]
  have hw := (hk v ω hω.1).symm.trans hω.2
  have ht := (hk v ξ hξ.1).symm.trans hξ.2
  exact newKey_congr _ _ _ _ _ _ _ (hw.trans ht.symm) (by rw [hw]; exact he)

end
end IntervalSums.Upper.Uniform
