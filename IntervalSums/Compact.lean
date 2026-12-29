/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ProtocolComplete
public import IntervalSums.DecoratedCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The compact dynamic program

Choose a single change of units. For each query-weight vector take all
legal tuples of the decorated finite grammar. The solver visits each of
them once. The result below counts visits and bounds witness size. It
does not assign unit cost to generating a tuple or evaluating a score.
-/
namespace IntervalSums.Compact
open Protocol Optimization Classical
noncomputable section

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

variable {n : ℕ} {A S I D : Type} [Fintype I] [Fintype D]
    (P : Instance n A S I D) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (w : D → ℝ) (c : Fin n → A → ℝ)

abbrev labelRules := rules P (Scale.levels P U) w (exponent ε)
abbrev Tuple := Decorated.Tuple P (Ordinary.integerTable P U) (ε/2/8) U.H
  (Scale.digits (ε/2)) (labelRules P U w)
abbrev grammar := Decorated.grammar P (Ordinary.integerTable P U) (ε/2/8) U.H
  (Scale.digits (ε/2)) (labelRules P U w)

theorem legal_value (hn : 0 < n) {z : Flow.Tree (Tuple P U w)}
    (hz : (grammar P U w).Accepted z) :
    ∃ x X, Feasible P U x X ∧
      penalized P w c (Scale.levels P U) (exponent ε) x X =
        z.total (Decorated.output c) + ∑ d, w d * Rounding.Layout.base P d ∧
      ∀ f, (Decorated.forget z).total (Ordinary.emit f) = ∑ i, f i (x i) := by
  obtain ⟨hy,ha⟩ := Decorated.sound hz
  obtain ⟨x,hx,hp,hf⟩ := Ordinary.sound hy
  have hp' : Scale.permitted P U x (Ordinary.erase (Decorated.forget z)) := hp
  refine ⟨x,Scale.decoded hp',⟨hx,_,hp',rfl⟩,?_,hf⟩
  rw [(accepts_iff P (Scale.levels P U) w (exponent ε) hn hp' c x _).mp ha,
    Decorated.total_output,hf,add_right_comm]

theorem realize (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) {x X} (hx : Feasible P U x X) :
    ∃ z, (grammar P U w).Accepted z ∧
      penalized P w c (Scale.levels P U) (exponent ε) x X =
        z.total (Decorated.output c) + ∑ d, w d * Rounding.Layout.base P d := by
  obtain ⟨hx,T,hp,rfl⟩ := hx
  have ha := Protocol.complete P (Scale.levels P U) w (exponent ε) hn hp
  obtain ⟨z,hz,_,_,hf⟩ := Decorated.encode (X := Ordinary.integerTable P U)
    (Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)) hx hp ha
  refine ⟨z,hz,?_⟩
  rw [Prices.tree_balance P (Scale.levels P U) w (exponent ε) hp c x,hf,add_right_comm]

variable [Fintype A] [Fintype S]

def transitions := (Finset.univ : Finset (Tuple P U w)).toList

theorem listed (t : Tuple P U w) : t ∈ transitions P U w :=
  Finset.mem_toList.mpr (Finset.mem_univ _)

def run := (grammar P U w).solve (Decorated.output c) (transitions P U w)

theorem none_iff (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hu : Scale.Certified P U) :
    (run P U w c).answer = none ↔ ¬ ∃ x, P.Accepted x := by
  unfold run
  rw [Flow.System.solve_none_iff _ _ _ (listed P U w)]
  apply not_congr
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,_,hf,_⟩ := legal_value P U w c hn hz
    exact ⟨x,hf.1⟩
  · rintro ⟨x,hx⟩
    obtain ⟨X,hf⟩ := feasible_ranks hu hx
    obtain ⟨z,hz,_⟩ := realize P U w c hn he he' hf
    exact ⟨z,hz⟩

theorem solution (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (hu : Scale.Certified P U)
    {z r} (ho : (run P U w c).answer = some (z,r)) :
    z.nodes ≤ (n+1)*(U.H+2) ∧ ∃ x, P.Accepted x ∧
      (∀ f, (Decorated.forget z).total (Ordinary.emit f) = ∑ i, f i (x i)) ∧
      ∀ y, P.Accepted y → P.payoff c w y - ε * mass w ≤ P.payoff c w x := by
  obtain ⟨hz,hr,hm⟩ := (grammar P U w).solve_total (Decorated.output c) _
    (listed P U w) ho
  obtain ⟨x,X,hf,hx,hf'⟩ := legal_value P U w c hn hz
  refine ⟨Decorated.nodes_le hz,x,hf.1,hf',hf.approximation w c hn he hu (resolution_bound he) ?_⟩
  intro y Y hy
  obtain ⟨z',hz',hval⟩ := realize P U w c hn he he' hy
  rw [hval,hx,hr]
  exact add_le_add_left (hm z' hz') _

def tagBound (n m : ℕ) := 2 ^ (165388 * 2^m) * (4 * (5*n+1))^512

theorem tag_size (n m : ℕ) : Fintype.card (Tag n m) ≤ tagBound n m := by
  apply le_trans _ (Packets.state_size n m)
  unfold Tag Packets.State Packets.Contents
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity)))

def bound (n H s a : ℕ) (ε : ℝ) :=
  Ordinary.tupleBound n H (Scale.digits (ε/2)) s a * (tagBound n (exponent ε) + 1)^3

theorem visits (he : 0 < ε) (he' : ε ≤ 1) :
    (run P U w c).visits ≤ bound n U.H (Fintype.card S) (Fintype.card A) ε := by
  unfold run
  have hd := Scale.digits_pos (by positivity : 0 < ε/2) (by linarith)
  apply (Decorated.solve_visits_bound c (transitions P U w) hd (Finset.nodup_toList _)).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (tag_size ..) _) _)

/-- The finite table is defined directly from the instance and accuracy.
The signed letter costs only enter the optimization over this table. -/
theorem compact_dp [Nonempty I] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ U : Scale.Reduction n (Scale.scales P) (ε/2), Scale.Certified P U ∧
      ∀ (w : D → ℝ) (c : Fin n → A → ℝ),
      let out := run P U w c
      out.visits ≤ bound n U.H (Fintype.card S) (Fintype.card A) ε ∧
      (out.answer = none ↔ ¬ ∃ x, P.Accepted x) ∧
      ∀ z r, out.answer = some (z,r) → z.nodes ≤ (n+1)*(U.H+2) ∧
        ∃ x, P.Accepted x ∧ (∀ f, (Decorated.forget z).total (Ordinary.emit f) = ∑ i, f i (x i)) ∧
          ∀ y, P.Accepted y → P.payoff c w y - ε * mass w ≤ P.payoff c w x := by
  obtain ⟨U,hu⟩ := Scale.checked_reduction P hn (by positivity : 0 < ε/2) (by linarith)
  exact ⟨U,hu,fun w c => ⟨visits P U w c he he',none_iff P U w c hn he he' hu,
    fun _ _ h => solution P U w c hn he he' hu h⟩⟩

end
end IntervalSums.Compact
