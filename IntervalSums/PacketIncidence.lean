/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketBudgetDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Charging all starting patterns at one physical cut

Both directional lookups at depth zero use the turns of the target
block. The coarser of the two exponents is therefore paid for by a
single directional record at this cut, or by the singleton term.
The address can occur in only one pattern, even for an arbitrary
schedule, and the turn observation counts it once in the whole tree.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System Finset GridFit TurnRead
noncomputable section

variable {m n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}

/-- A distance returned by the turn lookup has a genuine directional
record, except for the padded zero distance. -/
theorem lookup_sound (H h m : ℕ) (u : Fin (2^Full.cap m)) (b : Bool) :
    (lookup H m h u b).val = 0 ∨
    Shift.Records H h (Full.cap m) (u.val * 2^h) b (lookup H m h u b).val := by
  unfold lookup
  split
  · rename_i h
    exact .inr h.choose_spec
  · exact .inl rfl

theorem at_start (s : State n H D S (Fin (2^k))) (p : Pattern)
    {b : Fin (2^k)} (hb : s.2 = some b) (a : Bool) :
    let j : Role m := (0,p,0)
    let i := distance (distancesAt m id s) s.1.level.val j a
    i.val = 0 ∨ Shift.Records H s.1.level.val (Full.cap m)
      ((Turns.memory (Full.cap m) b.val).val * 2^s.1.level.val) a i.val := by
  dsimp only [distance]
  split
  · simpa only [distancesAt,height,Fin.val_zero,Nat.add_zero,Nat.sub_self,hb,
      Option.map_some,Option.getD_some,id_eq,ancestor,pow_zero,Nat.div_one] using
      lookup_sound H s.1.level.val m (Turns.memory _ b.val) a
  · exact .inl rfl

private theorem scale_bound (m t : ℕ) :
    288 / (↑(2 ^ (m-t) : ℕ) : ℝ) ≤
      8 * (36 * (2:ℝ)^t / 2^m) := by
  push_cast
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hp : (2:ℝ)^m ≤ (2:ℝ)^t * 2^(m-t) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem pattern_bound (m : ℕ) (s : State n H D S (Fin (2^k))) (p : Pattern)
    {b : Fin (2^k)} (hb : s.2 = some b) :
    288 / (↑(q (distancesAt m id s) s.1.level.val (0,p,0)) : ℝ) ≤
      8 * Turns.fee H s.1.level.val (Full.cap m) (Turns.memory _ b.val) (2^m) := by
  let j : Role m := (0,p,0)
  let d := distancesAt m id s
  have he (a : Bool) :
      288 / (↑(2 ^ exponent d s.1.level.val j a : ℕ) : ℝ) ≤
        8 * Turns.fee H s.1.level.val (Full.cap m) (Turns.memory _ b.val) (2^m) := by
    refine (scale_bound m ((distance d s.1.level.val j a).val / 2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Shift.le_penalty (by positivity)
      ((at_start (m := m) s p hb a).imp_right (fun hr => ⟨a,hr⟩))
  change 288 / (↑(2 ^ common d s.1.level.val j : ℕ) : ℝ) ≤ _
  unfold common
  rcases min_choice (exponent d s.1.level.val j false) (exponent d s.1.level.val j true)
    with hh|hh
  · rw [hh]
    exact he false
  · rw [hh]
    exact he true

def cutFee (P : Instance n A S I Z) (L : Levels I H) (m : ℕ)
    (s : State n H D S (Fin (2^k))) (z : Z) :=
  let h := RankData.level P L z
  match s.2 with
  | none => 0
  | some b =>
    localRead id h (P.addr z).cut.val (fun u => 8 * Turns.fee H h (Full.cap m) u (2^m))
      s.1.level.val s.1.lo.val (s.1.hi.val+1) b

theorem cutFee_nonneg (L : Levels I H) (m : ℕ) (s : State n H D S (Fin (2^k))) (z : Z) :
    0 ≤ cutFee P L m s z := by
  unfold cutFee localRead
  dsimp only
  split
  · exact le_rfl
  · split
    · exact mul_nonneg (by norm_num) (Shift.penalty_nonneg _ _ _ _ (by positivity))
    · exact le_rfl

namespace Schedule
variable (d : Schedule P H D m (Fin (2^k))) (s : State n H D S (Fin (2^k)))

def startTerm (p : Pattern) (z : Z) :=
  let j : Role m := (0,p,0)
  let e := common (distancesAt m id s) s.1.level.val j
  if s.2 ≠ none ∧ 0 < e then
    288 * (d.group s j).entry s.1.lo.val (s.1.hi.val+1) z / (↑(2^e : ℕ) : ℝ)
  else 0

theorem start_zero (p : Pattern) (z : Z) (hp : d.pattern z ≠ p.val) :
    d.startTerm s p z = 0 := by
  simp [startTerm,PairAddress.entry,PairAddress.active,group,hp]

theorem start_le (p : Pattern) (z : Z) :
    d.startTerm s p z ≤ |d.weight z| * cutFee P d.levels m s z := by
  have hz := mul_nonneg (abs_nonneg (d.weight z)) (cutFee_nonneg (P := P) d.levels m s z)
  unfold startTerm PairAddress.entry
  dsimp only
  split
  · rename_i hl
    split
    · rename_i ha
      obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hl.1
      have hh : s.1.level.val = RankData.level P d.levels z := ha.1.1.symm
      have hc : cutFee P d.levels m s z =
          8 * Turns.fee H s.1.level.val (Full.cap m) (Turns.memory _ b.val) (2^m) := by
        unfold cutFee
        rw [← hh,hb]
        exact if_pos ⟨rfl,ha.2⟩
      rw [hc]
      exact le_trans (le_of_eq (by rw [mul_comm (288:ℝ),mul_div_assoc]; rfl))
        (mul_le_mul_of_nonneg_left (pattern_bound m s p hb) (abs_nonneg (d.weight z)))
    · simpa using hz
  · exact hz

theorem all_starts (z : Z) :
    ∑ p : Pattern, d.startTerm s p z ≤ |d.weight z| * cutFee P d.levels m s z := by
  by_cases hp : ∃ p : Pattern, d.pattern z = p.val
  · obtain ⟨p,hp⟩ := hp
    rw [sum_eq_single_of_mem p (mem_univ _) (fun a _ h =>
      d.start_zero s a z (fun e => h (Subtype.ext (e.symm.trans hp))))]
    exact d.start_le s p z
  · rw [sum_eq_zero (fun p _ => d.start_zero s p z (fun e => hp ⟨p,e⟩))]
    exact mul_nonneg (abs_nonneg _) (cutFee_nonneg _ _ _ _)

variable [Fintype Z]

theorem pattern_total (p : Pattern) :
    let j : Role m := (0,p,0)
    let e := common (distancesAt m id s) s.1.level.val j
    (if s.2 ≠ none ∧ 0 < e then 288 * d.total s j / (↑(2^e : ℕ) : ℝ) else 0) =
      ∑ z, d.startTerm s p z := by
  unfold startTerm total PairAddress.total
  dsimp only
  split
  · simp only [mul_sum,sum_div]
  · simp

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
