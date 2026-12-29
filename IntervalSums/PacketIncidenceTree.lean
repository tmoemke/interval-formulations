/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketIncidence
public import IntervalSums.PacketVerifierTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From local packet budgets to the cuts of the projected tree

The bound depends on the turns of the cut alone. Projecting the
packet derivation and summing the turn observations therefore turns
the local inequalities into one penalty per address.
-/
namespace IntervalSums.Flow.Tree
open Finset

variable {T Z : Type}

theorem weighted_total [Fintype Z] (x : Tree T) (w : Z → ℝ) (f : Z → T → ℝ) :
    x.total (fun t => ∑ z, w z * f z t) = ∑ z, w z * x.total (f z) := by
  induction x <;> simp only [total, *,mul_add,sum_add_distrib]

theorem total_le_occurs [DecidableEq T] (x : Tree T) (f g : T → ℝ)
    (h : ∀ t, 0 < x.count t → f t ≤ g t) : x.total f ≤ x.total g := by
  induction x with
  | leaf a => exact h _ (count_top_pos _)
  | unary a y ih =>
    exact add_le_add (h _ (count_top_pos _))
      (ih fun t ht => h t (count_unary_pos.mpr (.inr ht)))
  | split a y z ih ih' =>
    exact add_le_add (h _ (count_top_pos _)) (add_le_add
      (ih fun t ht => h t (count_split_pos.mpr (.inr (.inl ht))))
      (ih' fun t ht => h t (count_split_pos.mpr (.inr (.inr ht)))))

end IntervalSums.Flow.Tree

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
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
local notation "G₀" => TurnRead.base P V k
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "systemAt" => Ports.system G₀ (envAt) (saved)

theorem Packet.budget_le (a : saved) (w : Z → ℝ) :
    a.budget w ≤ ∑ z, |w z| * cutFee P (Scale.levels P V) m (src a.tuple) z := by
  let d := a.schedule w
  let s := src a.tuple
  calc
    _ = ∑ p : Pattern, ∑ z, d.startTerm s p z :=
      Finset.sum_congr rfl fun p _ => d.pattern_total s p
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z _ => d.all_starts s z

omit [Fintype Z] in
theorem projected_fee {T : Flow.Tree fullTuple} (ht : (G₀).Accepted (T.map Prod.fst))
    (hk : Full.cap m ≤ k) (z : Z) :
    let h := RankData.level P (Scale.levels P V) z
    let j := (P.addr z).cut
    T.total (fun t => cutFee P (Scale.levels P V) m (src t.1) z) =
      8 * Shift.penalty V.H h (Full.cap m) (rank (T.map Prod.fst) j) (2^m) := by
  intro h j
  let g := fun u => 8 * Turns.fee V.H h (Full.cap m) u (2^m)
  have hh : h ≤ V.H + 1 := Nat.le_succ_of_le ((Scale.levels P V).height_le _)
  have E := read id j g (carries k) hk hh ht
  rw [Flow.Tree.map_total] at E
  have he (v : Choice P V k) : cutFee P (Scale.levels P V) m (src v) z =
      observe (localRead id h j.val g) v := by
    unfold observe cutFee
    cases (src v).2 <;> rfl
  simp_rw [he]
  refine E.trans ?_
  unfold g
  rw [Turns.fee_eq]

namespace VerifierTree
variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

include H

theorem budget_le :
    T.total (fun t => t.2.2.2.2.budget weight) ≤
      ∑ z, |weight z| * (8 * Shift.penalty V.H (RankData.level P (Scale.levels P V) z)
        (Full.cap m) (rank (T.map Prod.fst) (P.addr z).cut) (2^m)) := by
  let f := fun (z : Z) (t : fullTuple) =>
    cutFee P (Scale.levels P V) m (src t.1) z
  refine le_trans (T.total_le_occurs _ (fun t => ∑ z, |weight z| * f z t) ?_) ?_
  · intro t h
    obtain ⟨_,ht⟩ := H.witness t h
    dsimp only [f]
    rw [ht.tuple]
    exact t.2.2.2.2.budget_le weight
  · rw [Flow.Tree.weighted_total T (fun z => |weight z|) f]
    exact le_of_eq (Finset.sum_congr rfl fun z _ => congrArg (|weight z| * ·)
      (projected_fee H.projected ((Nat.le_add_left _ _).trans hk) z))

end VerifierTree
end
end IntervalSums.TurnRead.Physical
