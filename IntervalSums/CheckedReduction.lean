/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ScaleRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The gap-checking lemma

For a fixed accuracy, one choice of units and leading-digit precision
works simultaneously for all words, all shifts and all requested scores.
The permitted trees are defined entirely by local tests on physical
intervals, split decisions and contributions.
-/

namespace IntervalSums.Scale

open Marks Truncation
noncomputable section

/-- Least integer precision with `2^digits ≥ 16/ε`. -/
def digits (ε : ℝ) : ℕ := Nat.clog 2 ⌈16/ε⌉₊

variable {ε : ℝ}

theorem digits_pos (he : 0 < ε) (he' : ε ≤ 1) : 0 < digits ε := by
  apply Nat.clog_pos (by decide)
  rw [Nat.lt_ceil, Nat.cast_one, lt_div_iff₀ he]
  linarith

theorem digits_precision (he : 0 < ε) (he' : ε ≤ 1) :
    1 ≤ (ε/8) * 2^(digits ε - 1) := by
  apply precision _ (digits_pos he he')
  have hp := Nat.le_pow_clog (by decide : 1 < 2) ⌈16/ε⌉₊
  rw [mul_comm, ← div_le_iff₀ he]
  exact (Nat.le_ceil _).trans (by exact_mod_cast hp)

theorem digits_bound (he : 0 < ε) (he' : ε ≤ 1) :
    (2 : ℝ)^digits ε < 32/ε := by
  have hd := digits_pos he he'
  have hp : (2 : ℕ)^(digits ε - 1) < ⌈16/ε⌉₊ :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp (Nat.sub_lt hd (by decide))
  rw [Nat.lt_ceil, Nat.cast_pow, Nat.cast_ofNat, lt_div_iff₀ he] at hp
  rw [lt_div_iff₀ he, show digits ε = digits ε - 1 + 1 from (Nat.sub_add_cancel hd).symm,
    pow_succ]
  linarith

variable {n H : ℕ} {T : Tree} {X : ℕ → ℕ}

/-- The checked tree supplies the ranks required by the evaluation at meetings. -/
def decoded (hp : Tree.Permitted (digits ε) (ε/8) X n H T) : RankData n H where
  r := fun t => T.decode (H+1) 0 t.val
  mono := fun _ j hij => (hp.1.valid 0).mono (Nat.zero_le _) hij j.isLt
  bound := fun t => by simpa using ((hp.1.valid 0).bounds.2 _ (Nat.zero_le _) t.isLt).2

variable {A S I D : Type} (P : Instance n A S I D)

theorem decoded_error (he : 0 < ε) (he' : ε ≤ 1)
    (hp : Tree.Permitted (digits ε) (ε/8) X n H T) (L : Levels I H)
    (R : RankData n H) (hr : ∀ t, R.r t = Tree.cumulative X t.val) (d : D) :
    |R.checked P L d - (decoded hp).checked P L d| ≤ ε/8 := by
  unfold RankData.checked
  simp only [hr, decoded]
  let z := P.addr d
  let i := P.query z.index
  exact Checks.score_dist (digits_pos he he') (digits_precision he he') (hp.1.valid 0) hp.2
    (R := fun t => (Tree.cumulative X t : ℝ)) (fun t _ _ => by simp [Tree.cumulative])
    (Nat.zero_le i.a.val) (show i.a.val ≤ z.cut.val from z.left)
    (show z.cut.val ≤ i.b.val from z.right) i.b.isLt (L.pos z.index) z.score

variable [Fintype I] (U : Reduction n (scales P) ε) (x : Word n A)

/-- Permit a split tree when its shape and all local gap tests pass for
the word in the chosen units. No rank or error guarantee is assumed. -/
def permitted (T : Tree) : Prop :=
  Tree.Permitted (digits ε) (ε/8) (contrib P U x) n U.H T

/-- All shifts of all words survive the local checks. -/
theorem exact_tree (he : 0 < ε) (he' : ε ≤ 1) {c : ℕ} (hc : c < 2^U.H) :
    ∃ T : Tree, ∃ hp : permitted P U x T,
      ∀ t, (decoded hp).r t = (ranks P U x).r t + c := by
  obtain ⟨T, hp, heq⟩ := Tree.exact_shift (digits_pos he he') (digits_precision he he')
    (fits P U x) hc
  exact ⟨T, hp, fun t => heq t.val (Nat.le_of_lt_succ t.isLt)⟩

/-- At every address the costs of compression, integer rounding and gap
checking add to at most `3ε/8`. -/
theorem checked_error (he : 0 < ε) (he' : ε ≤ 1) (hp : permitted P U x T) (d : D) :
    |P.value x d - (decoded hp).checked P (levels P U) d| ≤ 3 * ε / 8 := by
  apply (abs_sub_le _ ((ranks P U x).checked P (levels P U) d) _).trans
  apply (add_le_add (score_error P U x d)
    (decoded_error P he he' hp (levels P U) (ranks P U x) (fun _ => rfl) d)).trans
  linarith

/-- The gap-checking lemma for all words of an instance. `short` bounds
the height, `alphabet` the number of possibilities for each truncated
distance, and `exact` and `sound` give both directions of the local test. -/
structure Certified : Prop where
  short : U.H ≤ height n (Fintype.card I) (8 * n / ε)
  alphabet : (↑((Finset.range (2^(U.H+1))).image (tau (digits ε))).card : ℝ)
    ≤ (U.H + 2 : ℝ) * (32 / ε)
  exact : ∀ (x : Word n A) (c : ℕ), c < 2^U.H →
    ∃ T : Tree, ∃ hp : permitted P U x T,
      ∀ t, (decoded hp).r t = (ranks P U x).r t + c
  sound : ∀ (x : Word n A) (T : Tree) (hp : permitted P U x T) (d : D),
    |P.value x d - (decoded hp).checked P (levels P U) d| ≤ 3 * ε / 8

theorem certified (he : 0 < ε) (he' : ε ≤ 1) : Certified P U := by
  refine ⟨short P U, ?_, fun x _ hc => exact_tree P U x he he' hc,
    fun x _ hp d => checked_error P U x he he' hp d⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (digits_bound he he').le
    (by positivity : 0 ≤ (U.H + 2 : ℝ)))
  exact_mod_cast tau_card (digits_pos he he') U.H

/-- A single certified reduction exists without a bound on the numerical
range of the input contributions or query scales. -/
theorem checked_reduction [Nonempty I] (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ U : Reduction n (scales P) ε, Certified P U := by
  obtain ⟨U⟩ := reduce P hn he he'
  exact ⟨U, certified P U he he'⟩

/-- In particular, one permitted tree pays a small penalty for the
entire signed objective. This uses a single shift for all addresses. -/
theorem Certified.good_tree [Fintype D] (hc : Certified P U) (w : D → ℝ) (m : ℕ) :
    ∃ T : Tree, ∃ hp : permitted P U x T,
      (decoded hp).penalty P (levels P U) w m ≤ 324 / 2^m * mass w := by
  obtain ⟨c, hlt, hb⟩ := good_shift U.H (Full.cap m) (RankData.level P (levels P U))
    ((ranks P U x).center P) w (by positivity : 0 < (2:ℝ)^m)
  obtain ⟨T, hp, heq⟩ := hc.exact x c hlt
  refine ⟨T, hp, ?_⟩
  have he : (decoded hp).center P = fun d => (ranks P U x).center P d + c :=
    funext fun _ => heq _
  rw [RankData.penalty, he]
  exact hb

end
end IntervalSums.Scale
