/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutFormulation
public import IntervalSums.CutStable

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local coefficients on the expanded paths

Step j enters cut j. At j = 0 we use a dummy step with both ends at the
initial state. It carries the endpoint tests and the scores at cut zero.
Each step reads the old and new exact prefixes and the two table indices
per coordinate. No interval needs a separate coordinate in the state.
-/

namespace IntervalSums.CutLocal
open CutFormulation CutPaths CutCounters CutVector CutStable Finset
variable {Y C I D A G E : Type} {n h l B N : ℕ}

/-- The two endpoint tests are independent even when a = b. -/
def localTests (a b Q j p q u v u' v' : ℕ) :=
  (if j = a then mismatch u' 0 else 0) +
  (if j = b then mismatch v' 0 else 0) +
  (if a < j ∧ j ≤ b then link Q (q-p) u v u' v' else 0)

theorem localTests_empty (a Q j p q u v u' v' : ℕ) :
    localTests a a Q j p q u v u' v' =
      if j = a then mismatch u' 0 + mismatch v' 0 else 0 := by
  by_cases hj : j = a <;> simp [localTests, hj]

theorem row_split {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) (Q : ℕ)
    (P X Z : ℕ → ℕ) (hp : Nondecreasing P) :
    rowFailures Q P X Z a b =
      ∑ j : Fin (n+1), localTests a b Q j.val (P (j.val-1)) (P j.val)
        (X (j.val-1)) (Z (j.val-1)) (X j.val) (Z j.val) := by
  rw [rowFailures_eq hp, Fin.sum_univ_eq_sum_range
    (fun j => localTests a b Q j (P (j-1)) (P j) (X (j-1)) (Z (j-1)) (X j) (Z j))]
  simp only [localTests, sum_add_distrib, sum_ite_eq', mem_range,
    if_pos (show a < n+1 by omega), if_pos (show b < n+1 by omega)]
  congr 1
  rw [← sum_filter]
  refine sum_bij (fun t _ => a+t+1) ?_ ?_ ?_ ?_
  · simp only [mem_filter, mem_range]
    omega
  · intro t _ s _ he
    omega
  · intro j hj
    simp only [mem_filter, mem_range] at hj
    exact ⟨j-a-1, mem_range.mpr (by omega), by omega⟩
  · intro t _
    rw [Nat.add_sub_cancel]
    rfl

/-- Prefix bound N and B bits for an index in each coordinate. -/
abbrev State (C : Type) (N B : ℕ) := C → Fin (N+1) × Fin (2^B)

theorem card_state [Fintype C] [DecidableEq C] :
    Fintype.card (State C N B) = ((N+1)*2^B)^Fintype.card C := by
  simp [State]

variable (M : CutFormulation.Instance Y C I D A n h l)

theorem prefix_le (y : Y) (c : C) (j : ℕ) (hj : j ≤ n) : M.R y c j ≤ M.g j := by
  induction j with
  | zero => rw [M.zero]; exact Nat.zero_le _
  | succ j ih =>
    have hi := ih (by omega)
    have hs := M.size y c j hj
    have hg : M.g j < M.g (j+1) := M.hg (Nat.lt_succ_self j)
    omega

/-- The state at a physical cut. Values outside the path are clamped. -/
def state (x : Expanded Y C n B) (j : ℕ) : State C (M.g n) B :=
  fun c => (⟨M.R x.1 c (min j n), Nat.lt_succ_of_le
    ((prefix_le M x.1 c _ (min_le_right ..)).trans (M.hg.monotone (min_le_right ..)))⟩,
    x.2 c ⟨min j n, Nat.lt_succ_of_le (min_le_right ..)⟩)

theorem prefix_eq (x : Expanded Y C n B) (c : C) (j : ℕ) (hj : j ≤ n) :
    (state M x j c).1.val = M.R x.1 c j := by
  simp [state, min_eq_left hj]

def entry (T : Tables C I) (j : ℕ) (q : State C N B) (c : C) : CutLists.Pair I :=
  (T c j).getD (q c).2.val (0,0)

theorem entry_eq (T : Tables C I) (x : Expanded Y C n B) (c : C) (j : ℕ) :
    entry T j (state M x j) c = read T x.2 c j := rfl


variable [Fintype C]

/-- Number of failed tests charged to the step entering j for row i. -/
def failuresAt (T : Tables C I) (j : ℕ) (u v : State C N B) (i : I) :=
  ∑ c, localTests (M.a i) (M.b i) (2^min (M.lev c i) l) j
    ((u c).1.val / 2^(M.lev c i-l)) ((v c).1.val / 2^(M.lev c i-l))
    ((entry T (j-1) u c).1 i) ((entry T (j-1) u c).2 i)
    ((entry T j v c).1 i) ((entry T j v c).2 i)

theorem bad_eq (T : Tables C I) (x : Expanded Y C n B) (i : I) :
    M.bad T x i =
      ∑ j : Fin (n+1), failuresAt M T j.val (state M x (j.val-1)) (state M x j.val) i := by
  unfold CutFormulation.Instance.bad tests CutRead.bad failuresAt
  rw [sum_comm (s := univ (α := Fin (n+1)))]
  refine sum_congr rfl fun c _ => ?_
  unfold CutStrideLists.strideErrors
  simp only [Function.comp_apply]
  rw [row_split (M.hab i) (M.hbn i) _ _ _ _ (fun _ _ h => Nat.div_le_div_right (M.mono x.1 c h))]
  refine sum_congr rfl fun j _ => ?_
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  simp only [prefix_eq M x c _ hj, prefix_eq M x c (j.val-1) (by omega), entry_eq]

noncomputable section

variable [Fintype I]

def price (T : Tables C I) (μ : I → ℝ) (j : ℕ) (u v : State C N B) :=
  ∑ i, μ i * failuresAt M T j u v i

theorem charge_eq (T : Tables C I) (μ : I → ℝ) (x : Expanded Y C n B) :
    charge μ (M.bad T) x =
      ∑ j : Fin (n+1), price M T μ j.val (state M x (j.val-1)) (state M x j.val) := by
  unfold charge price
  simp only [bad_eq, Nat.cast_sum, mul_sum]
  rw [sum_comm]


/-- Only the entering arc and the destination indices enter the score.
The old prefixes and entries are used for tests but never for scoring. -/
def scoreAt (T : Tables C I) (label : D → G → A) (j : ℕ) (g : G) (v : State C N B) (d : D) : ℝ :=
  if j = M.cut d then
    M.score d (label d g)
      (CutRead.estimate M.query M.cut M.lev l M.scale (fun (_ : Unit) c _ => entry T j v c) () d)
  else 0

/-- Labels for addresses at cut zero may be fixed on the dummy arc. -/
def ReadsArc (arc : Y → Fin (n+1) → G) (label : D → G → A) : Prop :=
  ∀ y d (j : Fin (n+1)), j.val = M.cut d → label d (arc y j) = M.arc y d

omit [Fintype C] [Fintype I] in
theorem output_eq (T : Tables C I) (arc : Y → Fin (n+1) → G) (label : D → G → A)
    (harc : ReadsArc M arc label) (x : Expanded Y C n B) (d : D) :
    M.output T x d =
      ∑ j : Fin (n+1), scoreAt M T label j.val (arc x.1 j) (state M x j.val) d := by
  let k : Fin (n+1) := ⟨M.cut d, Nat.lt_succ_of_le ((M.hj d).2.trans (M.hbn _))⟩
  rw [sum_eq_single k]
  · rw [scoreAt, if_pos (show k.val = M.cut d from rfl), harc _ _ _ rfl]
    rfl
  · intro j _ hj
    exact if_neg (show j.val ≠ M.cut d from fun he => hj (Fin.ext he))
  · simp

/-- An expanded transition is an original arc with an origin and a
destination state. -/
abbrev Edge (G C : Type) (N B : ℕ) := G × State C N B × State C N B

def transition (arc : Y → Fin (n+1) → G) (x : Expanded Y C n B) (j : Fin (n+1)) :
    Edge G C (M.g n) B :=
  (arc x.1 j, state M x (j.val-1), state M x j.val)

variable [Fintype G] [DecidableEq C]

theorem card_edge :
    Fintype.card (Edge G C N B) = Fintype.card G * (((N+1)*2^B)^Fintype.card C)^2 := by
  unfold Edge
  rw [Fintype.card_prod, Fintype.card_prod, card_state, sq]

/-- Incidence vector, one unit for the transition chosen at each cut. -/
def marg (arc : Y → Fin (n+1) → G) (x : Expanded Y C n B) (j : Fin (n+1))
    (e : Edge G C (M.g n) B) : ℝ := by
  classical
  exact if e = transition M arc x j then 1 else 0


variable [AddCommGroup E] [Module ℝ E]

/-- Linear extension of a family of transition coefficients. -/
def linearRead (f : Fin (n+1) → Edge G C N B → E) :
    (Fin (n+1) → Edge G C N B → ℝ) →ₗ[ℝ] E where
  toFun z := ∑ j, ∑ e, z j e • f j e
  map_add' u v := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' t v := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_assoc]

omit [Fintype I] in
theorem linearRead_marg (f : Fin (n+1) → Edge G C (M.g n) B → E)
    (arc : Y → Fin (n+1) → G) (x : Expanded Y C n B) :
    linearRead f (marg M arc x) = ∑ j, f j (transition M arc x j) := by
  classical
  change (∑ j, ∑ e, marg M arc x j e • f j e) = _
  simp [marg, ite_smul]

/-- The three simultaneous linear outputs used by Instance.joint. -/
def readout (T : Tables C I) (μ : I → ℝ) (label : D → G → A) (orig : Fin (n+1) → G → E) :
    (Fin (n+1) → Edge G C (M.g n) B → ℝ) →ₗ[ℝ] E × (D → ℝ) × ℝ :=
  linearRead fun j e =>
    (orig j e.1, scoreAt M T label j.val e.1 e.2.2, price M T μ j.val e.2.1 e.2.2)

/-- The only hypotheses concern the base graph. Its entering arc
identifies the label at each address, and its additive coefficients
recover the original marginals. No goodness of the selected entries
or of the total price is assumed. -/
theorem readout_eq (T : Tables C I) (μ : I → ℝ)
    (arc : Y → Fin (n+1) → G) (label : D → G → A) (harc : ReadsArc M arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (arc y j) = e y)
    (x : Expanded Y C n B) :
    readout M T μ label orig (marg M arc x) = (e x.1, M.output T x, charge μ (M.bad T) x) := by
  rw [readout, linearRead_marg]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.fst_sum]
    exact he x.1
  · funext d
    simp only [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
    exact (output_eq M T arc label harc x d).symm
  · rw [Prod.snd_sum, Prod.snd_sum]
    exact (charge_eq M T μ x).symm


open Mixed
variable [Fintype D]

omit [Fintype G] [DecidableEq C] in
/-- With an additive exact path term, the penalized objective is a sum
of transition rewards. The weights may have either sign. -/
theorem penalized_eq (T : Tables C I)
    (arc : Y → Fin (n+1) → G) (label : D → G → A) (harc : ReadsArc M arc label)
    (w : D → ℝ) (cost : Y → ℝ) (f : Fin (n+1) → G → ℝ)
    (hf : ∀ y, ∑ j, f j (arc y j) = cost y) (x : Expanded Y C n B) :
    M.penalized T cost w x =
      ∑ j : Fin (n+1), (CutVector.value w (f j (arc x.1 j))
        (scoreAt M T label j.val (arc x.1 j) (state M x j.val)) -
          price M T (alpha M.query w) j.val (state M x (j.val-1)) (state M x j.val)) := by
  rw [CutFormulation.Instance.penalized, charge_eq, sum_sub_distrib]
  unfold CutVector.value
  rw [sum_add_distrib, hf]
  simp only [output_eq M T arc label harc, mul_sum]
  rw [sum_comm (s := univ (α := D))]

/-- Joint approximation with the concrete transition marginals. The
remaining approximation concerns the scalar scores on these marginals. -/
theorem joint [Fintype Y] [Nonempty C] [Nonempty I]
    {S J : Type} [Fintype S] [Fintype J] [Nonempty J] {ε : ℝ} {μ : I → ℝ}
    (arc : Y → Fin (n+1) → G) (label : D → G → A) (harc : ReadsArc M arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (arc y j) = e y)
    (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {P : ℕ} (hP : 0 < P) {p : Exponent} (hp : Anchor.AtMost P p)
    (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ ε / 4)
    (scalar : S → J) (ν : J → ℝ) (r : Exponent) (η : ℝ) (s : Y → S → ℝ) :
    let δ := (ε / 4) ^ P
    let B := bits (Fintype.card I) (Fintype.card C) h l δ
    let H := convexHull ℝ (Set.range fun y => ((e y, s y), M.actual y))
    ∃ T : Tables C I, (∀ c j, (T c j).length = 2^B) ∧
      ∀ Q : Set ((Fin (n+1) → Edge G C (M.g n) B → ℝ) × (S → ℝ)),
        Approx scalar ν r η (convexHull ℝ (Set.range fun x : Expanded Y C n B =>
          (marg M arc x, s x.1))) Q →
        CutCompose.JointCover scalar ν r η M.query μ p ε H
          (CutCompose.project (readout M T μ label orig) δ Q) ∧
        CutCompose.JointCover scalar ν r η M.query μ p ε
          (CutCompose.project (readout M T μ label orig) δ Q) H := by
  intro δ B H
  obtain ⟨T, ht, hq⟩ := M.joint (U := Fin (n+1) → Edge G C (M.g n) B → ℝ)
    e hμ hs hP hp hε hl scalar ν r η s
  exact ⟨T, ht, fun Q => hq _ _ Q (readout_eq M T μ arc label harc e orig he)⟩

end
end IntervalSums.CutLocal
