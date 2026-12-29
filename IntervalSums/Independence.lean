/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Independence of the compact transition table

The choice of scores, the signs of the score weights and the letter
costs may all change. At fixed absolute weights the same transitions
remain available, with exactly the same sources, letters and children.
Only the prices attached to them have to be recomputed.
-/
namespace IntervalSums
open Protocol Geometry Prices Packets
noncomputable section

variable {n H J m : ℕ} {A S I D : Type} {P Q : Instance n A S I D}

/-- The two instances agree on the input except for the score functions. -/
structure Instance.SameData (P Q : Instance n A S I D) : Prop where
  initial : P.initial = Q.initial
  final : P.final = Q.final
  transition : P.transition = Q.transition
  contribution : P.contribution = Q.contribution
  query : P.query = Q.query
  index : ∀ d, (P.addr d).index = (Q.addr d).index
  cut : ∀ d, (P.addr d).cut = (Q.addr d).cut

namespace Instance.SameData

variable (h : P.SameData Q) (L : Levels I H) {w v : D → ℝ}
    (hw : ∀ d, |w d| = |v d|)

include h

theorem cuts : Rounding.cuts P = Rounding.cuts Q := by
  funext i d
  simp only [Rounding.cuts, h.index, h.cut, h.query]

theorem level : RankData.level P L = RankData.level Q L := by
  funext d
  simp only [RankData.level, h.index]

theorem ordinary_root (X : Fin n → A → ℕ) (δ : ℝ) (H J : ℕ) :
    (Ordinary.grammar P X δ H J).root = (Ordinary.grammar Q X δ H J).root := by
  simp only [Ordinary.grammar, h.initial, h.final]

omit h in
private theorem ordinary_imp (ht : P.transition = Q.transition)
    {X : Fin n → A → ℕ} {δ : ℝ} {s : Ordinary.State n H J S}
    {a : Ordinary.Move n A} {k : Flow.Branch (Ordinary.State n H J S)}
    (hr : Ordinary.Rule P X δ s a k) : Ordinary.Rule Q X δ s a k := by
  cases hr with
  | stop l e s g => exact .stop l e s g
  | step i a v l o t g y r u f z c => exact .step i a v l o t g y r u f (ht ▸ z) c
  | left v l i j f r g => exact .left v l i j f r g
  | right v l i j f r g => exact .right v l i j f r g
  | split i a v u l j f r e d b c z p g =>
    exact .split i a v u l j f r e d b c (ht ▸ z) p g

theorem ordinary_rule (X : Fin n → A → ℕ) (δ : ℝ) (s : Ordinary.State n H J S)
    (a : Ordinary.Move n A) (k : Flow.Branch (Ordinary.State n H J S)) :
    Ordinary.Rule P X δ s a k ↔ Ordinary.Rule Q X δ s a k :=
  ⟨ordinary_imp h.transition, ordinary_imp h.transition.symm⟩

include hw

theorem magnitude (e : ℕ) (d : D) : |weight P L w e d| = |weight Q L v e d| := by
  simp only [weight, Rounding.atHeight, h.level L]
  split <;> first | exact hw d | rfl

variable [Fintype D]

theorem coordinate (e : ℕ) :
    Grid.coord n (weight P L w e) (Rounding.cuts P) =
      Grid.coord n (weight Q L v e) (Rounding.cuts Q) := by
  funext t
  simp only [Grid.coord, Grid.massBelow, Grid.total, h.cuts, h.magnitude L hw]

theorem grid_eq (b : Tag n m) (e l k δ : ℕ) :
    grid P L w b e l k δ = grid Q L v b e l k δ := by
  simp only [grid, gridRead, h.coordinate L hw]

theorem task_eq (b : Tag n m) (e l k δ : ℕ) (p : Fin 96) (i : Fin 3) :
    task P L w b e l k δ p i = task Q L v b e l k δ p i := by
  simp only [task, h.grid_eq L hw]

theorem readCell_eq (e R l r : ℕ) :
    readCell P (weight P L w e) R l r = readCell Q (weight Q L v e) R l r := by
  funext t
  simp only [readCell, h.coordinate L hw]

theorem opens_eq (b : Tag n m) (e l u : ℕ) :
    opens P L w b e l u = opens Q L v b e l u := by
  simp only [opens, h.grid_eq L hw, h.readCell_eq L hw]

theorem relay_eq (e l u k δ : ℕ) (p : Fin 96) (i : Fin 3) (g : Demand)
    (x : Option (Tag n m)) :
    relay P L w e l u k δ p i g x = relay Q L v e l u k δ p i g x := by
  cases x <;> simp only [relay, h.task_eq L hw]

omit h hw in
theorem protocol_root (P Q : Instance n A S I D) (w v : D → ℝ) (m : ℕ) :
    (rules P L w m).root = (rules Q L v m).root := rfl

theorem protocol_leaf (m : ℕ) :
    (rules P L w m).leaf = (rules Q L v m).leaf := by
  funext l u b
  simp only [rules, h.opens_eq L hw, correct, h.task_eq L hw]

theorem protocol_node (m : ℕ) :
    (rules P L w m).node = (rules Q L v m).node := by
  funext e l s u b x y
  simp only [rules, step, h.opens_eq L hw, h.task_eq L hw, h.relay_eq L hw]

omit h hw in
private theorem extra_imp {B : Type} {W W' : Decorated.Rules B}
    (hl : W.leaf = W'.leaf) (hn : W.node = W'.node)
    {s : Ordinary.State n H J S} {a : Ordinary.Move n A}
    {k : Flow.Branch (Ordinary.State n H J S)} {x y z : Option B}
    (hr : Decorated.Extra W s a k x y z) : Decorated.Extra W' s a k x y z := by
  have he (b) : W.entry s b = W'.entry s b := by
    cases b <;> simp only [Decorated.Rules.entry, hl]
  cases hr with
  | stop ok => exact .stop ((he _).mp ok)
  | step ok => exact .step ((he _).mp ok)
  | left ok => exact .left (hn ▸ ok)
  | right ok => exact .right (hn ▸ ok)
  | split ok => exact .split (hn ▸ ok)

theorem extra (s : Ordinary.State n H J S) (a : Ordinary.Move n A)
    (k : Flow.Branch (Ordinary.State n H J S)) (x y z : Option (Tag n m)) :
    Decorated.Extra (rules P L w m) s a k x y z ↔
      Decorated.Extra (rules Q L v m) s a k x y z :=
  ⟨extra_imp (h.protocol_leaf L hw m) (h.protocol_node L hw m),
   extra_imp (h.protocol_leaf L hw m).symm (h.protocol_node L hw m).symm⟩

omit hw in
theorem root (X : Fin n → A → ℕ) (δ : ℝ) (J m : ℕ) :
    (Decorated.grammar P X δ H J (rules P L w m)).root =
      (Decorated.grammar Q X δ H J (rules Q L v m)).root := by
  simp only [Decorated.grammar, h.ordinary_root X δ H J, rules]

theorem transition_iff (X : Fin n → A → ℕ) (δ : ℝ) (s : Ordinary.State n H J S)
    (a : Ordinary.Move n A) (k : Flow.Branch (Ordinary.State n H J S))
    (x y z : Option (Tag n m)) :
    Ordinary.Rule P X δ s a k ∧ Decorated.Extra (rules P L w m) s a k x y z ↔
      Ordinary.Rule Q X δ s a k ∧ Decorated.Extra (rules Q L v m) s a k x y z :=
  and_congr (h.ordinary_rule X δ s a k) (h.extra L hw s a k x y z)

/-- The bijection changes only the two proofs of admissibility. -/
def tupleEquiv (h : P.SameData Q) (L : Levels I H) (hw : ∀ d, |w d| = |v d|)
    (X : Fin n → A → ℕ) (δ : ℝ) (J m : ℕ) :
    Decorated.Tuple P X δ H J (rules P L w m) ≃
      Decorated.Tuple Q X δ H J (rules Q L v m) where
  toFun t := ⟨(⟨t.1.1.1, (h.ordinary_rule X δ _ _ _).mp t.1.1.2⟩, t.1.2),
    (h.extra L hw _ _ _ _ _ _).mp t.2⟩
  invFun t := ⟨(⟨t.1.1.1, (h.ordinary_rule X δ _ _ _).mpr t.1.1.2⟩, t.1.2),
    (h.extra L hw _ _ _ _ _ _).mpr t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem same_tuple (X : Fin n → A → ℕ) (δ : ℝ) (J m : ℕ)
    (t : Decorated.Tuple P X δ H J (rules P L w m)) :
    let t' := h.tupleEquiv L hw X δ J m t
    Decorated.src t' = Decorated.src t ∧
    Ordinary.move (Decorated.base t') = Ordinary.move (Decorated.base t) ∧
    Decorated.kids t' = Decorated.kids t := ⟨rfl,rfl,rfl⟩

omit hw
variable [Fintype I] {ε : ℝ}

omit [Fintype D] in
theorem scales : Scale.scales P = Scale.scales Q := by
  simp only [Scale.scales, h.query]

/-- Use the very same unit conversion, with the scale parameter of the
reduction transported along equality of the sets of query scales. -/
def reuse (h : P.SameData Q) (U : Scale.Reduction n (Scale.scales P) ε) :
    Scale.Reduction n (Scale.scales Q) ε where
  H := U.H
  unit := U.unit
  scale := U.scale
  short := by rw [← h.scales]; exact U.short
  inRange := by rw [← h.scales]; exact U.inRange
  fits := U.fits
  error := by rw [← h.scales]; exact U.error

omit [Fintype D] in
theorem table (U : Scale.Reduction n (Scale.scales P) ε) :
    Ordinary.integerTable P U = Ordinary.integerTable Q (h.reuse U) := by
  funext i a
  simp only [Ordinary.integerTable, reuse, h.contribution]

omit [Fintype D] in
theorem levels (U : Scale.Reduction n (Scale.scales P) ε) :
    Scale.levels P U = Scale.levels Q (h.reuse U) := by
  unfold Scale.levels
  congr 1 <;> funext i <;> simp only [reuse,h.query]

include hw

omit [Fintype I] in
/-- Root and transitions for possibly distinct presentations of the
same level and integer contribution tables. -/
theorem unchanged {L' : Levels I H} (hL : L = L') {X X' : Fin n → A → ℕ} (hX : X = X')
    (δ : ℝ) (J m : ℕ) :
    let G := Decorated.grammar P X δ H J (rules P L w m)
    let G' := Decorated.grammar Q X' δ H J (rules Q L' v m)
    G.root = G'.root ∧
    ∃ F : Decorated.Tuple P X δ H J (rules P L w m) ≃
          Decorated.Tuple Q X' δ H J (rules Q L' v m),
      ∀ t, G'.src (F t) = G.src t ∧
        Ordinary.move (Decorated.base (F t)) = Ordinary.move (Decorated.base t) ∧
        G'.kids (F t) = G.kids t := by
  subst L' X'
  exact ⟨h.root L X δ J m, h.tupleEquiv L hw X δ J m, h.same_tuple L hw X δ J m⟩

set_option synthInstance.maxSize 2048
set_option maxRecDepth 3000

/-- Theorem 5, independence for the enumerated compact program. The
root predicates coincide and the transition lists agree up to permutation
after updating their membership proofs. No letter cost enters this table. -/
theorem compact [Fintype A] [Fintype S] (U : Scale.Reduction n (Scale.scales P) (ε/2)) :
    let V := h.reuse U
    (Compact.grammar P U w).root = (Compact.grammar Q V v).root ∧
    ∃ F : Compact.Tuple P U w ≃ Compact.Tuple Q V v,
      ((Compact.transitions P U w).map F).Perm (Compact.transitions Q V v) ∧
      ∀ t, (Compact.grammar Q V v).src (F t) = (Compact.grammar P U w).src t ∧
        Ordinary.move (Decorated.base (F t)) = Ordinary.move (Decorated.base t) ∧
        (Compact.grammar Q V v).kids (F t) = (Compact.grammar P U w).kids t := by
  intro V
  obtain ⟨hr,F,hF⟩ := h.unchanged _ hw (h.levels U) (h.table U)
    (ε/2/8) (Scale.digits (ε/2)) (Optimization.exponent ε)
  refine ⟨hr,F,?_,hF⟩
  apply (List.perm_ext_iff_of_nodup (List.Nodup.map F.injective (Finset.nodup_toList _))
    (Finset.nodup_toList _)).mpr
  intro t
  exact iff_of_true (List.mem_map.mpr ⟨F.symm t, Compact.listed P U w _, F.apply_symm_apply _⟩)
    (Compact.listed Q V v t)

/-- In particular arbitrary signed letter costs yield the same visit count. -/
theorem visits [Fintype A] [Fintype S] (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (c c' : Fin n → A → ℝ) :
    (Compact.run P U w c).visits = (Compact.run Q (h.reuse U) v c').visits := by
  obtain ⟨_,_,hp,_⟩ := h.compact hw U
  rw [Compact.run, Compact.run, Flow.System.solve_visits, Flow.System.solve_visits]
  simpa only [List.length_map] using hp.length_eq

end Instance.SameData
end
end IntervalSums
