/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRoles
public import IntervalSums.Decorated

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relating the edge lists to computations at the incident tuple

The depth counts downward from a target. Moving up one tree edge
decrements that depth, leaving the pattern and grid unchanged.
An incoming edge has no list for a depth-zero computation.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated
noncomputable section

variable {m : ℕ}

abbrev Linked (m : ℕ) := {u : Role m // 0 < u.1.val}

def parent (z : Linked m) : Role m :=
  (⟨z.val.1.val - 1,by omega⟩,z.val.2)

theorem parent_injective : Function.Injective (parent (m := m)) := by
  intro z w e
  have he : z.val.1.val - 1 = w.val.1.val - 1 := congrArg (fun u => u.1.val) e
  have hz := z.property
  have hw := w.property
  have hp := congrArg Prod.snd e
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) hp)

theorem depth (z : Linked m) : (parent z).1.val + 1 = z.val.1.val :=
  Nat.sub_add_cancel z.property

theorem height_parent (h : ℕ) (z : Linked m) :
    height (h+1) (parent z) = height h z.val := by
  have hd := depth z
  unfold height
  omega

/-- Child and parent can acquire different neighbors at the child's
own height. Only the inherited entries are used on this edge. -/
def Agrees (child up : Distance m) (h : ℕ) :=
  ∀ i, h < i → i ≤ h + m → child i = up i

variable {child up : Distance m} {h : ℕ}

theorem distance_parent (hk : Agrees child up h) (z : Linked m) (a : Bool) :
    distance up (h+1) (parent z) a = distance child h z.val a := by
  have ht : height h z.val ≤ h + m := Nat.add_le_add_left (Nat.le_of_lt_succ z.val.1.isLt) _
  rw [distance,distance,height_parent,← hk (height h z.val) (Nat.lt_add_of_pos_right z.property) ht]
  rfl

theorem common_parent (hk : Agrees child up h) (z : Linked m) :
    common up (h+1) (parent z) = common child h z.val := by
  simp only [common,exponent,distance_parent hk]

/-- Every child list comes from a strictly nonterminal computation. -/
theorem active_parent (hk : Agrees child up h) (z : Linked m)
    (hz : Active child h z.val) :
    Active up (h+1) (parent z) ∧ (parent z).1.val < common up (h+1) (parent z) := by
  have hs : (parent z).1.val < common up (h+1) (parent z) := by
    rw [common_parent hk]
    exact Nat.succ_le_iff.mp ((depth z).le.trans hz.1)
  exact ⟨⟨hs.le,by rw [common_parent hk]; exact hz.2⟩,hs⟩

/-- The two marks requested for different arguments remain distinguished
by the same colors on both sides of the edge. -/
theorem store_parent (hk : Agrees child up h) (z : Linked m) (a : Bool)
    (ha : z.val.2.1.val a ≠ none) :
    store up (h+1) ⟨(parent z,a),ha⟩ =
      (color (m := m) ⟨(z.val,a),ha⟩,grid (parent z) (distance child h z.val a)) := by
  unfold store
  simp only [distance_parent hk]
  rfl

variable {n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}

/-- Truthful patterns are assigned to addresses, so even addresses of
one query lying in different target blocks may use different patterns. -/
structure Schedule (P : Instance n A S I Z) (H D m : ℕ) (B : Type) where
  levels : Levels I H
  weight : Z → ℝ
  pattern : Z → Bool → Option Bool
  distances : State n H D S B → Distance m

namespace Schedule

variable (d : Schedule P H D m B) (s : State n H D S B)

/-- A cut belongs to an inclusive physical interval. The absent label
on an ordinary zero-arc continuation prevents a second computation. -/
def serves (u : Role m) (z : Z) :=
  s.2 ≠ none ∧ d.weight z ≠ 0 ∧
  RankData.level P d.levels z = height s.1.level.val u ∧
  d.pattern z = u.2.1.val ∧
  s.1.lo.val ≤ (P.addr z).cut.val ∧ (P.addr z).cut.val ≤ s.1.hi.val

theorem unique {u v : Role m} {z : Z} (hu : d.serves s u z) (hv : d.serves s v z)
    (hl : u.2.2 = v.2.2) : u = v := by
  have he := hu.2.2.1.symm.trans hv.2.2.1
  unfold height at he
  exact Prod.ext (Fin.ext (Nat.add_left_cancel he))
    (Prod.ext (Subtype.ext (hu.2.2.2.1.symm.trans hv.2.2.2.1)) hl)

def live (u : Role m) :=
  Active (d.distances s) s.1.level.val u ∧ ∃ z, d.serves s u z

abbrev Local := {u : Role m // d.live s u}
abbrev Incoming := {z : Linked m // d.live s z.val}

def fromSource : d.Incoming s ↪ d.Local s :=
  ⟨fun z => ⟨z.val.val,z.property⟩,
    fun _ _ e => by
      have he := congrArg Subtype.val e
      exact Subtype.ext (Subtype.ext he)⟩

theorem size : Fintype.card (d.Local s) ≤ (m+1) * (8 * (m+1)) :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (roles m).le

theorem empty_top (hs : s.1.level.val = H+1) : IsEmpty (d.Local s) := by
  constructor
  intro u
  obtain ⟨z,hz⟩ := u.property.2
  have he := hz.2.2.1
  have hh : RankData.level P d.levels z ≤ H := d.levels.height_le _
  unfold height at he
  omega

theorem empty_continuation (hs : s.2 = none) : IsEmpty (d.Local s) := by
  constructor
  intro u
  obtain ⟨z,hz⟩ := u.property.2
  exact hz.1 hs

variable {s} {v : State n H D S B}

/-- The geometric facts needed only when the child carries a label. -/
def Below (v s : State n H D S B) : Prop :=
  v.2 ≠ none → s.2 ≠ none ∧ s.1.level.val = v.1.level.val + 1 ∧
    s.1.lo.val ≤ v.1.lo.val ∧ v.1.hi.val ≤ s.1.hi.val

theorem serves_parent (hv : Below v s) (j : Linked m) {z : Z}
    (hz : d.serves v j.val z) : d.serves s (parent j) z := by
  obtain ⟨hs,he,hl,hr⟩ := hv hz.1
  obtain ⟨_,hw,hh,hp,ha,hb⟩ := hz
  exact ⟨hs,hw,by rw [he,height_parent,hh],hp,hl.trans ha,hb.trans hr⟩

theorem live_parent (hv : Below v s)
    (hk : Agrees (d.distances v) (d.distances s) v.1.level.val)
    (j : Linked m) (hj : d.live v j.val) :
    d.live s (parent j) ∧
      (parent j).1.val < common (d.distances s) s.1.level.val (parent j) := by
  obtain ⟨ha,z,hz⟩ := hj
  have he := (hv hz.1).2.1
  have hu := active_parent hk j ha
  rw [← he] at hu
  exact ⟨⟨hu.1,z,d.serves_parent hv j hz⟩,hu.2⟩

/-- Separate embeddings are used for each child. Two child lists
may read the same random computation at their common parent. -/
def fromChild (hv : Below v s)
    (hk : Agrees (d.distances v) (d.distances s) v.1.level.val) :
    d.Incoming v ↪ d.Local s :=
  ⟨fun z => ⟨parent z.val,(d.live_parent hv hk _ z.property).1⟩,
    fun _ _ e => Subtype.ext (parent_injective (congrArg Subtype.val e))⟩

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
