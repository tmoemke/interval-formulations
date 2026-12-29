/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading exact labels on a selected pattern

The displacement bit in a selected argument is the difference of the
two block indices. If an argument was dropped, its saturated value is
correct whenever the blocks are at distance at least two. This isolates
the cost of missing a nearby anchor from resolution and scale errors.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles
noncomputable section

variable {H : ℕ} {I : Type} (L : Levels I H) (i : I) {q x y : ℕ}

def Accurate (o : Option Bool) (h x y : ℕ) : Prop :=
  match o with
  | none => ¬ y / 2^h ≤ x / 2^h + 1
  | some c => x / 2^h + c.toNat = y / 2^h

theorem clip_read (hq : 0 < q) (c : Bool)
    (hc : Accurate (some c) (L.height i) x y) :
    clip (step L q i *
      ((bucket q (L.height i) y:ℝ) - bucket q (L.height i) x + (↑(if c then q else 0):ℝ))) =
      answer (L.scale i) (Full.read (L.height i) q x) (Full.read (L.height i) q y) := by
  have he : Full.origin (L.height i) y =
      Full.origin (L.height i) x + c.toNat * 2^(L.height i) := by
    change x / 2^(L.height i) + c.toNat = y / 2^(L.height i) at hc
    rw [Full.origin,Full.origin,← hc,Nat.add_mul]
  have hs := L.pos i
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  rw [step,answer,bucket_read,bucket_read,he]
  congr 1
  cases c <;> norm_num <;> field_simp
  ring

theorem read_near (hq : 0 < q) (x y : ℕ) :
    |answer (L.scale i) x y -
      answer (L.scale i) (Full.read (L.height i) q x) (Full.read (L.height i) q y)| ≤
        4 / (q:ℝ) := by
  have hs := L.pos i
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  apply (answer_dist hs (Full.read_dist (L.height i) x hq)
    (Full.read_dist (L.height i) y hq)).trans
  field_simp
  linarith [L.lower i]

theorem argument_read (p : Pattern) (b : Bool) (hq : 0 < q)
    (hc : Accurate (p.val b) (L.height i) x y) :
    |answer (L.scale i) x y - argument L p q i b
      (bucket q (L.height i) (if b then x else y))
      (bucket q (L.height i) (if b then y else x))| ≤ 4 / (q:ℝ) := by
  unfold argument
  cases ho : p.val b with
  | none =>
    rw [ho] at hc
    rw [Full.far (L.pos i) (L.upper i) (show ¬ y / 2^(L.height i) ≤ x / 2^(L.height i) + 1 from hc)]
    dsimp
    rw [sub_self,abs_zero]
    positivity
  | some c =>
    rw [ho] at hc
    have hr := clip_read L i hq c hc
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,hr] <;> exact read_near L i hq _ _

end
end IntervalSums.Upper.NamedKey.GridFit.Target

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace Packet

variable (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (R : RankData n V.H) (z : Z)

def accurate (b : Bool) : Prop :=
  let u := P.query (P.addr z).index
  let t := (P.addr z).cut
  Target.Accurate (a.selection z b) (RankData.level P (Scale.levels P V) z)
    (R.r (if b then t else u.a)) (R.r (if b then u.b else t))

omit [Fintype Z] in
theorem exactPayoff_good (ht : a.targets z) (p : Pattern) (hp : a.selection z = p.val)
    (ha : ∀ b, a.accurate R z b) :
    |R.checked P (Scale.levels P V) z - a.exactPayoff R z| ≤
      4 / (↑(2 ^ a.bandCount p : ℕ) : ℝ) := by
  let L := Scale.levels P V
  have hq := Nat.two_pow_pos (a.bandCount p)
  have he (b : Bool) := Target.argument_read L (P.addr z).index p b hq (by
    rw [← hp]
    exact ha b : Target.Accurate (p.val b) (L.height (P.addr z).index)
      (R.r (if b then (P.addr z).cut else (P.query (P.addr z).index).a))
      (R.r (if b then (P.query (P.addr z).index).b else (P.addr z).cut)))
  rw [exactPayoff_eq a R p z hp]
  unfold exactLabel targetLabel
  rw [← ht.2.1]
  exact ((P.addr z).score.lip (clip_mem _) (clip_mem _)
    (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)).trans
    (max_le (he false) (he true))

omit [Fintype Z] in
theorem exactPayoff_off (hp : a.selection z = fun _ => none)
    (ha : ∀ b, a.accurate R z b) :
    R.checked P (Scale.levels P V) z = a.exactPayoff R z := by
  let L := Scale.levels P V
  have he (b : Bool) := ha b
  simp only [accurate,hp,Target.Accurate] at he
  rw [exactPayoff_none a R z hp]
  unfold RankData.checked
  exact congrArg₂ (P.addr z).score.eval
    (Full.far (L.pos _) (L.upper _) (he false)) (Full.far (L.pos _) (L.upper _) (he true))

omit [Fintype I] [Fintype Z] in
private theorem score_unit (F : Score) {x y x' y' : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hx' : x' ∈ Set.Icc (0:ℝ) 1) (hy' : y' ∈ Set.Icc (0:ℝ) 1) :
    |F.eval x y - F.eval x' y'| ≤ 1 := by
  apply (F.lip hx hy hx' hy').trans
  rw [max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith [hx.1,hx'.2],by linarith [hx'.1,hx.2]⟩,
    ⟨by linarith [hy.1,hy'.2],by linarith [hy'.1,hy.2]⟩⟩

omit [Fintype Z] in
theorem exactPayoff_unit :
    |R.checked P (Scale.levels P V) z - a.exactPayoff R z| ≤ 1 := by
  by_cases hp : a.selection z = fun _ => none
  · rw [exactPayoff_none a R z hp]
    exact score_unit (P.addr z).score (clip_mem _) (clip_mem _)
      ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩
  · rw [exactPayoff_eq a R ⟨a.selection z,hp⟩ z rfl]
    exact score_unit (P.addr z).score (clip_mem _) (clip_mem _)
      (Target.argument_mem _ _ _ _ _ _ _) (Target.argument_mem _ _ _ _ _ _ _)

end Packet

end
end IntervalSums.TurnRead.Physical
