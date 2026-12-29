/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsGrid
public import IntervalSums.PacketEntry
public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reindexing the population at a starting packet

There is one depth-zero copy for every argument pattern and every
band below its common resolution. Expand its normalized law into an
ordinary weighted sum on addresses. Empty groups and coefficients
equal to zero have no contribution.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated GridFit Finset
noncomputable section

variable {m : ℕ} (d : Distance m) (h : ℕ)

/-- The starting bands of a pattern, with no gaps and no padding. -/
def startRole (p : Pattern) (j : Fin (common d h (0,p,0))) : Reserved d h :=
  ⟨(0,p,⟨j.val,Nat.lt_succ_of_le ((Nat.le_of_lt j.isLt).trans (common_le _ _ _))⟩),
   Nat.zero_le _,j.isLt⟩

private def startEmbed : (Σ p : Pattern, Fin (common d h (0,p,0))) ↪ Reserved d h :=
  ⟨fun z => startRole d h z.1 z.2, by
    rintro ⟨p,i⟩ ⟨p',j⟩ he
    have ep : p = p' := congrArg (fun r : Reserved d h => r.val.2.1) he
    subst p'
    have ej : i = j := Fin.ext (congrArg (fun r : Reserved d h => r.val.2.2.val) he)
    subst j
    rfl⟩

theorem sum_startRole (f : Reserved d h → ℝ) :
    (∑ r : Reserved d h, if r.val.1.val = 0 then f r else 0) =
      ∑ p : Pattern, ∑ j : Fin (common d h (0,p,0)), f (startRole d h p j) := by
  rw [← sum_filter]
  have he : univ.filter (fun r : Reserved d h => r.val.1.val = 0) =
      univ.map (startEmbed d h) := by
    ext r
    constructor
    · intro hr
      obtain ⟨⟨t,p,j⟩,ha⟩ := r
      have et : t = 0 := Fin.ext (mem_filter.mp hr).2
      subst t
      exact mem_map.mpr ⟨⟨p,⟨j.val,ha.2⟩⟩,mem_univ _,rfl⟩
    · intro hr
      obtain ⟨j,_,rfl⟩ := mem_map.mp hr
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [he,sum_map,Fintype.sum_sigma]
  rfl

namespace Schedule

variable {n H D q l : ℕ} {S A I Z B : Type} [Fintype Z] {P : Instance n A S I Z}
    (s : Schedule P H D m B) (v : State n H D S B) (u : Role m)

theorem weighted_band (hv : v.2 ≠ none) (L : Levels I H)
    (code : Option Z → Target.Record Z q l) (hc : ∀ i, (code i).1 = i)
    (f : Target.Record Z q l → ℝ) (label : Z → ℕ)
    (hf : ∀ z, s.serves v u z →
      f (code (some z)) = Target.band P L s.weight u.2.1 (label z) (code (some z))) :
    s.total v u * ((s.address v u).map code).avg f =
      ∑ z, if s.serves v u z then s.weight z *
        Target.difference P L u.2.1 q l z (label z)
          (code (some z)).2.1.val (code (some z)).2.2.val else 0 := by
  rw [Flow.Law.map_avg,total,address,PairAddress.weighted]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : s.serves v u z
  · have hh := ((s.serves_iff _ _ _).mp hz).2
    rw [if_pos hz]
    change _ * f (code (some z)) = _
    rw [hf z hz,Target.band,hc,PairAddress.signed]
    unfold PairAddress.entry at hh ⊢
    split at hh
    · rename_i h
      rw [if_pos h]
      change |s.weight z| * _ = _
      split
      · rename_i hn
        rw [abs_of_neg hn,neg_mul_neg]
      · rename_i hn
        rw [abs_of_nonneg (not_lt.mp hn)]
    · exact (lt_irrefl _ hh).elim
  · have hu : (s.group v u).entry v.1.lo.val (v.1.hi.val+1) z = 0 :=
      le_antisymm (not_lt.mp fun he => hz ((s.serves_iff _ _ _).mpr ⟨hv,he⟩))
        (PairAddress.entry_nonneg _ _ _ _)
    rw [hu,zero_mul,if_neg hz]

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles

namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical Labels Labels.Multi Anchor.Subdivision Anchor.Subdivision.Witness
  Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {a b d n H : ℕ} {S A I Z : Type}
    (P : Instance n A S I Z) (L : Levels I H) (p : PatternRoles.Pattern)

/-- At common resolution one, there are no bands. Both proxy labels
then vanish independently of any hypothesis on the source vectors. -/
theorem pair_telescope_if (ha : d ≤ a) (hb : d ≤ b)
    (x : Fin (perfect a).size → ℝ) (y : Fin (perfect b).size → ℝ)
    (hx : 0 < d → ∀ i j, (perfect a).leftOf i j → x i ≤ x j)
    (hy : 0 < d → ∀ i j, (perfect b).leftOf i j → y i ≤ y j)
    (cut cut' : Option Z → ℝ) (z : Z) (v : ℕ) :
    let u := point (Grid.dyadic (Nat.zero_le d) ha) x (cut (some z))
    let u' := point (Grid.dyadic (Nat.zero_le d) hb) y (cut' (some z))
    let record := fun j : Fin d =>
      Draw.pairCode (Grid.dyadic j.isLt.le ha) (Grid.dyadic j.isLt.le hb)
        x y cut cut' (some z)
    (∑ j : Fin d, difference P L p (2^d) j.val z v (record j).2.1.val (record j).2.2.val) =
      payoff P L p (2^d) z v u.val u'.val - payoff P L p (2^d) z v 0 0 := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · intro u u' record
    have hu : u.val = 0 := by simp
    have hu' : u'.val = 0 := by simp
    rw [hu,hu',sub_self]
    simp
  exact pair_telescope P L p ha hb x y (hx hd) (hy hd) cut cut' z v

end
end IntervalSums.Upper.NamedKey.GridFit.Target

