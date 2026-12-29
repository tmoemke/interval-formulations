/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutDyadic
public import IntervalSums.CutTables
public import IntervalSums.CutRational
public import IntervalSums.CutArcLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating counter tables from rational prices

We take slots, query endpoints, dyadic levels, and a rational budget as
input. Integer multiplicities and list indices are computed before the
path is chosen. The construction works also when every price is zero.
-/

namespace IntervalSums.CutConstruct
open CutPaths CutStrideLists CutLocal CutGraph CutVector Mixed

variable {V G Y C I D A : Type} {n h l : ℕ} [Fintype I] [Fintype C]

def width (m d h l : ℕ) (δ : ℚ) : ℕ :=
  2*2^l * CutCode.rankBits (CutDyadic.precision (2^l) d δ) m h

def generate (g : ℕ → ℕ) (n h l : ℕ) (a b : I → ℕ)
    (lev : C → I → ℕ) (ω : I → ℚ) (δ : ℚ) : Tables C I :=
  fun c j => CutTables.tables (g n) h (2^l)
    (CutDyadic.precision (2^l) (Fintype.card C) δ)
    (CutDyadic.copies ω) (lev c) (fun t => 2^min t l) (g ∘ a) (g ∘ b) (g j)

theorem width_eq (m d h l : ℕ) (δ : ℚ) :
    width m d h l δ = bits m d h l δ := by
  rw [width,CutDyadic.precision_eq,bits]

variable [Nonempty C] [Nonempty I]
  (M : CutFormulation.Instance Y C I D A n h l)

theorem stride (ω : I → ℚ) (hω : ∀ i, 0 ≤ ω i) {δ : ℚ} (hd : 0 < δ) (c : C) :
    StrideGuarantee n (width (Fintype.card I) (Fintype.card C) h l δ)
      (fun i => (ω i : ℝ)) ((δ : ℝ)/Fintype.card C) (M.lev c)
      (fun t => 2^min t l) M.a M.b M.g (fun t => 2^(t-l))
      (generate M.g n h l M.a M.b M.lev ω δ c) := by
  let d := Fintype.card C
  have hp : 0 < (δ : ℝ) / d := div_pos (by exact_mod_cast hd)
    (by exact_mod_cast (Fintype.card_pos (α := C)))
  obtain ⟨hk,hp'⟩ := CutLists.precision hp (show 0 < 2^l by positivity)
  have hw (i) : 0 ≤ (ω i : ℝ) := by exact_mod_cast hω i
  have hg : CutCounters.Nondecreasing M.g := fun _ _ hle => M.hg.monotone hle
  have hh := CutTables.tables_spec (n := M.g n) (h := h) (K := 2^l)
    (fun i => (ω i : ℝ)) hw hk hp' (M.lev c) (fun t => 2^min t l)
    (M.g ∘ M.a) (M.g ∘ M.b) (M.hl c) (fun t _ => Nat.pow_pos (by decide))
    (fun t _ => (CutVector.dyadic_caps t l).2)
    (fun i => hg (M.hab i)) (fun i => hg (M.hbn i))
  rw [width, CutDyadic.precision_eq]
  unfold generate
  rw [CutDyadic.precision_eq, CutDyadic.copies_eq]
  exact restrict_lists (s := fun t => 2^(t-l)) hw M.hab M.hbn hg M.hg0
    (fun _ _ => Nat.pow_dvd_pow 2 (Nat.sub_le_sub_right (Nat.le_succ _) l)) hh

/-- The actual generated tables have the required length, and each
original path extends at the claimed price. -/
theorem witnesses (ω : I → ℚ) (hω : ∀ i, 0 ≤ ω i) {δ : ℚ} (hd : 0 < δ) :
    let T := generate M.g n h l M.a M.b M.lev ω δ
    let B := width (Fintype.card I) (Fintype.card C) h l δ
    (∀ c j, (T c j).length = 2^B) ∧
      ∀ y, ∃ x : Expanded Y C n B, x.1 = y ∧
        charge (fun i => (ω i : ℝ)) (M.bad T) x ≤ (δ : ℝ) * ∑ i, (ω i : ℝ) := by
  obtain ⟨hl,_,hw⟩ := witnesses_of_tables (Y := Y) (δ := (δ : ℝ)) _
    M.lev l M.a M.b M.hab M.hbn M.g _ (stride M ω hω hd)
  exact ⟨hl,hw M.R M.mono M.zero M.size⟩

variable [Fintype D] [DecidableEq I] [DecidableEq C] [DecidableEq V]
  (R : Rational.Input G C I D n)

def select (src dst : G → V) (inc : Fin n → G → C → ℕ) (u B : ℕ)
    (cs : List C) (gs : List G) (check : Fin (n+1) → G → Bool) (T : Tables C I) :
    Option (Fin (n+1) → G) :=
  (Rational.run R src dst inc u B cs gs check T).map (fun p j => (p j).1)

def solve (g : ℕ → ℕ) (h : ℕ) (ε : ℚ) (src dst : G → V)
    (inc : Fin n → G → C → ℕ) (cs : List C) (gs : List G)
    (check : Fin (n+1) → G → Bool) : Option (Fin (n+1) → G) :=
  let T := generate g n h R.resolution R.a R.b R.lev (Rational.weight R) (ε/4)
  let B := width (Fintype.card I) (Fintype.card C) h R.resolution (ε/4)
  select R src dst inc (g n) B cs gs check T

omit [Fintype I] [Nonempty I] [Fintype C] [Nonempty C] [DecidableEq C] in
theorem weight_eq (label : D → G → A) (hr : Rational.Represents R M label) :
    (fun i => (Rational.weight R i : ℝ)) = alpha M.query (fun d => (R.w d : ℝ)) := by
  funext i
  rw [Rational.weight,alpha,Rat.cast_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hr.query]
  by_cases h : M.query d = i <;> simp [h]

theorem signed [Nonempty Y] (P : Base M V G)
    (label : D → G → A) (hr : Rational.Represents R M label) (ha : ReadsArc M P.arc label)
    {ε : ℚ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ (ε : ℝ) / 4)
    (cs : List C) (gs : List G) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check) :
    let w := fun d => (R.w d : ℝ)
    let cost := fun y => ∑ j, (R.orig j (P.arc y j) : ℝ)
    ∃ x, solve R M.g h ε P.graph.src P.graph.dst P.inc cs gs check = some (P.arc x) ∧
      ∀ y, value w (cost y) (M.actual y) - ε * mass w ≤ value w (cost x) (M.actual x) := by
  intro w cost
  let T := generate M.g n h l M.a M.b M.lev (Rational.weight R) (ε/4)
  let B := width (Fintype.card I) (Fintype.card C) h l (ε/4)
  have hn (i) : 0 ≤ Rational.weight R i := by
    unfold Rational.weight
    exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  obtain ⟨_,hw⟩ := witnesses M _ hn (show 0 < ε/4 by positivity)
  rw [weight_eq M R label hr] at hw
  simp only [Rat.cast_div,Rat.cast_ofNat,sum_alpha] at hw
  have hb (c : Y → ℝ) (x : Expanded Y C n B)
      (hx : ∀ z, M.penalized T c w z ≤ M.penalized T c w x) :
      ∀ y, value w (c y) (M.actual y) - ε * mass w ≤ value w (c x.1) (M.actual x.1) :=
    penalized_best c M.actual Prod.fst w (M.error T) (by positivity) hl hw x hx
  obtain ⟨x,hx,hbest⟩ := Rational.signed_of_best R label P hr ha T hb cs gs hcs hgs check hc
  refine ⟨x.1,?_,hbest⟩
  unfold solve
  simp only [hr.res,hr.left,hr.right,hr.levels]
  change select R P.graph.src P.graph.dst P.inc (M.g n) B cs gs check T = _
  rw [select, hx]
  rfl

omit [DecidableEq I] in
/-- The averaged LP with explicitly generated lists, for rational weights
and accuracy. Every choice of weight vector gives one LP for all objectives. -/
theorem finite [Fintype G] [Fintype Y] {E : Type} [AddCommGroup E] [Module ℝ E]
    (P : Base M V G) (label : D → G → A) (ha : ReadsArc M P.arc label)
    (e : Y → E) (orig : Fin (n+1) → G → E) (he : ∀ y, ∑ j, orig j (P.arc y j) = e y)
    (μ : I → ℚ) (hμ : ∀ i, 0 ≤ μ i) (hs : ∑ i, μ i = 1)
    {q : ℕ} (hq : 0 < q) {p : Exponent} (hp : Anchor.AtMost q p)
    {ε : ℚ} (hε : 0 < ε) (hl : (2 : ℝ) / 2^l ≤ (ε : ℝ) / 4) :
    let δ := (ε / 4)^q
    let B := width (Fintype.card I) (Fintype.card C) h l δ
    let T := generate M.g n h l M.a M.b M.lev μ δ
    let ν := fun i => (μ i : ℝ)
    (∀ c j, (T c j).length = 2^B) ∧
      Approx M.query ν p ε (convexHull ℝ (Set.range fun y => (e y, M.actual y)))
        (CutGraph.project (P.expand B) (readout M T ν label orig) δ) := by
  intro δ B T ν
  obtain ⟨ht,hw⟩ := witnesses M μ hμ (show 0 < δ by unfold δ; positivity)
  have ht' : ∑ i, (μ i : ℝ) = 1 := by exact_mod_cast hs
  rw [ht',mul_one] at hw
  refine ⟨ht,?_⟩
  rw [P.finite_eq B T ν _ label ha e orig he]
  exact approximation e M.actual Prod.fst (M.error T) (by positivity)
    (fun i => by exact_mod_cast hμ i) ht' hq hp (by exact_mod_cast hε.le)
    (by simpa only [δ, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using
      quarter_budget hq (by positivity) hl) hw

/-- Raw rational data for the signed objective. The user of the algorithm
does not supply a list, a precision or a dyadic scale assignment. -/
structure Problem (G C I D : Type) (n : ℕ) where
  query : D → I
  cut : D → ℕ
  a : I → ℕ
  b : I → ℕ
  scale : C → I → ℚ
  w : D → ℚ
  orig : Fin (n+1) → G → ℚ
  score : D → G → (C × Bool → ℚ) → ℚ

namespace Problem
variable (Z : Problem G C I D n)

def prepare (u : ℕ) (ε : ℚ) : Rational.Input G C I D n where
  query := Z.query
  cut := Z.cut
  a := Z.a
  b := Z.b
  lev c i := CutDyadic.level u (Z.scale c i)
  resolution := CutDyadic.resolution ε
  scale := Z.scale
  w := Z.w
  orig := Z.orig
  score := Z.score

/-- Rational input to original arc sequence. -/
def run (g : ℕ → ℕ) (ε : ℚ) (src dst : G → V)
    (inc : Fin n → G → C → ℕ) (cs : List C) (gs : List G)
    (check : Fin (n+1) → G → Bool) : Option (Fin (n+1) → G) :=
  solve (Z.prepare (g n) ε) g (CutDyadic.height (g n)) ε src dst inc cs gs check

variable (X : CutParameters.Data Y C I D A n) (label : D → G → A)

structure Models : Prop where
  query : Z.query = X.query
  cut : Z.cut = X.cut
  left : Z.a = X.a
  right : Z.b = X.b
  scale : ∀ c i, (Z.scale c i : ℝ) = X.scale c i
  score : ∀ d g (v : C × Bool → ℚ), (∀ u, v u ∈ Set.Icc (0:ℚ) 1) →
    (Z.score d g v : ℝ) = X.score d (label d g) (fun u => v u)

omit [Fintype C] [Fintype I] [Fintype D] [Nonempty C] [Nonempty I]
  [DecidableEq C] [DecidableEq I] in
theorem represents (hz : Z.Models X label) (ε : ℚ) :
    Rational.Represents (Z.prepare (X.g n) ε) (X.build ε) label := by
  refine ⟨hz.query,hz.cut,hz.left,hz.right,?_,CutDyadic.resolution_eq ε,hz.scale,hz.score⟩
  funext c i
  change CutDyadic.level (X.g n) (Z.scale c i) = CutParameters.level (X.g n) (X.scale c i)
  rw [CutDyadic.level_eq,hz.scale]

/-- End-to-end correctness for a nonempty language. This theorem concerns
the result of the recurrence. It does not bound the number of tape steps. -/
theorem correct [Nonempty Y] {ε : ℚ} (hε : 0 < ε)
    (P : Base (X.build ε) V G) (hz : Z.Models X label)
    (ha : ReadsArc (X.build ε) P.arc label)
    (cs : List C) (gs : List G) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check) :
    let w := fun d => (Z.w d : ℝ)
    let cost := fun y => ∑ j, (Z.orig j (P.arc y j) : ℝ)
    let actual := (X.build ε).actual
    ∃ x, Z.run X.g ε P.graph.src P.graph.dst P.inc cs gs check = some (P.arc x) ∧
      ∀ y, value w (cost y) (actual y) - ε * mass w ≤ value w (cost x) (actual x) :=
  signed (X.build ε) (Z.prepare (X.g n) ε) P label (Z.represents X label hz ε) ha hε
    (CutParameters.resolution_error (by exact_mod_cast hε)) cs gs hcs hgs check hc

omit [Nonempty I] [Nonempty C] in
theorem select_none_iff (P : Base M V G) (B : ℕ) (T : Tables C I)
    (cs : List C) (gs : List G) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check) :
    select R P.graph.src P.graph.dst P.inc (M.g n) B cs gs check T = none ↔
      ¬ Nonempty Y := by
  classical
  let F := P.expand B
  have he : P.checkExpansion B check = F.permit := by
    funext j e
    exact Bool.eq_iff_iff.mpr ((P.checkExpansion_spec B hc j e).trans
      (by rw [Layered.permit, decide_eq_true_iff]))
  let es := Enumeration.edges (M.g n) B cs gs
  have hs := F.longest_spec es (Enumeration.edges_complete _ _ hcs hgs) (Rational.reward R T)
  rw [select,Option.map_eq_none_iff]
  change Longest.run F.src F.dst es (P.checkExpansion B check) (Rational.reward R T) = none ↔ _
  rw [he]
  change F.longest es (Rational.reward R T) = none ↔ _
  cases hf : F.longest es (Rational.reward R T) with
  | none =>
    rw [hf] at hs
    refine ⟨fun _ h => ?_,fun _ => rfl⟩
    obtain ⟨y⟩ := h
    exact hs _ (P.legal_transition (y,fun _ _ => ⟨0,by positivity⟩))
  | some p =>
    rw [hf] at hs
    obtain ⟨x,_⟩ := (P.legal_iff B p).mp hs.1
    exact ⟨fun h => by contradiction,fun h => (h ⟨x.1⟩).elim⟩

omit [Nonempty I] [Nonempty C] in
/-- The same executable detects an empty input language. -/
theorem none_iff (ε : ℚ) (P : Base (X.build ε) V G)
    (cs : List C) (gs : List G) (hcs : ∀ c, c ∈ cs) (hgs : ∀ g, g ∈ gs)
    (check : Fin (n+1) → G → Bool) (hc : P.graph.Checks check) :
    Z.run X.g ε P.graph.src P.graph.dst P.inc cs gs check = none ↔ ¬ Nonempty Y := by
  unfold run solve
  exact select_none_iff (X.build ε) _ P _ _ cs gs hcs hgs check hc

end Problem
end IntervalSums.CutConstruct
