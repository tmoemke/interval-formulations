/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.FlowSolveCorrect
public import IntervalSums.OrdinaryLP

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Optimizing the ordinary system

A valid subtree has at most one node per pair of physical cut and level
in its rectangle. At level zero the single-child refinement of a leaf
uses at most one node for each cut, including its final stop. Thus even
the fully expanded witness has at most `(n + 1) * (H + 2)` nodes.

The solver takes a list of permitted tuples. The application below
separates the correctness of that enumeration from the maximization.
-/

namespace IntervalSums

def Flow.Tree.nodes {T : Type} : Flow.Tree T → ℕ
  | .leaf _ => 1
  | .unary _ x => x.nodes + 1
  | .split _ x y => x.nodes + y.nodes + 1

namespace Ordinary
variable {n H D : ℕ} {A S I Z R : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {s : State n H D S} {y : Flow.Tree (Tuple P X δ H D)}

def State.width (s : State n H D S) := s.hi.val - s.lo.val + 1

theorem node_rectangle (hy : (grammar P X δ H D).Valid s y) :
    s.lo.val ≤ s.hi.val ∧ y.nodes ≤ s.width * (s.level.val + 1) := by
  induction hy with
  | leaf t he =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .leaf at he
    subst k
    dsimp only at ht
    change s.lo.val ≤ s.hi.val ∧ 1 ≤ s.width * (s.level.val + 1)
    cases ht with
    | stop h eq => simp [State.width,h,eq]
  | @unary t v he x _ ih =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .unary _ at he
    subst k
    dsimp only at ht
    change s.lo.val ≤ s.hi.val ∧ x.nodes + 1 ≤ s.width * (s.level.val + 1)
    cases ht with
    | step i a _ h low inside g hv l u =>
      simp only [State.width,h,low,hv,l,u,Fin.val_castSucc,Fin.val_succ,zero_add,mul_one] at *
      omega
    | left _ h l u | right _ h l u =>
      rw [← l,← u,show s.width = v.width by rw [State.width,l.symm,u.symm]; rfl,h,Nat.mul_succ]
      exact ⟨ih.1,Nat.add_le_add ih.2 (Nat.succ_pos _)⟩
  | @split t v u he x z _ _ ih ih' =>
    obtain ⟨⟨s,m,k⟩,ht⟩ := t
    change k = .split _ _ at he
    subst k
    dsimp only at ht
    change s.lo.val ≤ s.hi.val ∧ x.nodes + z.nodes + 1 ≤ s.width * (s.level.val + 1)
    cases ht with
    | split i a _ _ h hu l r j j' =>
      have hw : v.width + u.width = s.width := by
        have h1 := ih.1
        have h2 := ih'.1
        simp only [State.width,l,r,j,j',Fin.val_castSucc,Fin.val_succ] at *
        omega
      have hz := ih'.2
      rw [hu] at hz
      have hb := Nat.add_le_add ih.2 hz
      rw [← Nat.add_mul,hw] at hb
      rw [h,Nat.mul_succ]
      refine ⟨?_,Nat.add_le_add hb (Nat.succ_pos _)⟩
      have h1 := ih.1
      have h2 := ih'.1
      simp only [l,r,j,j',Fin.val_castSucc,Fin.val_succ] at *
      omega

theorem nodes_le (hy : (grammar P X δ H D).Accepted y) : y.nodes ≤ (n+1)*(H+2) := by
  have hb := (node_rectangle hy.2).2
  obtain ⟨hh,hl,hr,_⟩ := hy.1
  simpa only [State.width,hh,hl,hr,Fin.val_zero,Fin.val_last,Nat.sub_zero] using hb

section Generic
variable [Add R] [LinearOrder R] [DecidableEq (State n H D S)]
  [DecidablePred (grammar P X δ H D).root]

theorem solve_visits_bound [Fintype S] [Fintype A] (hD : 0 < D) (f : Tuple P X δ H D → R)
    (ts : List (Tuple P X δ H D)) (hn : ts.Nodup) :
    ((grammar P X δ H D).solve f ts).visits ≤ tupleBound n H D (Fintype.card S) (Fintype.card A) := by
  rw [Flow.System.solve_visits]
  exact hn.length_le_card.trans (tuples hD)

variable [AddLeftMono R] [AddRightMono R]

theorem solve_result (f : Tuple P X δ H D → R) (ts : List (Tuple P X δ H D))
    (hall : ∀ t, t ∈ ts) {a : R} (ho : ((grammar P X δ H D).solve f ts).answer = some (y,a)) :
    y.nodes ≤ (n+1)*(H+2) ∧ y.score f = a ∧
    (∀ z, (grammar P X δ H D).Accepted z → z.score f ≤ a) ∧
    ∃ x : Word n A, P.Accepted x ∧ Marks.Tree.Permitted D δ (steps X x) n H (erase y) ∧
      ∀ g, y.total (emit g) = ∑ i, g i (x i) := by
  obtain ⟨hy,ha,hm⟩ := (grammar P X δ H D).solve_optimal f ts hall ho
  exact ⟨nodes_le hy,ha,hm,sound hy⟩

end Generic

section Reduced
variable [Fintype I] {ε : ℝ} (P : Instance n A S I Z) (U : Scale.Reduction n (Scale.scales P) ε)
  [DecidableEq (State n U.H (Scale.digits ε) S)] [DecidablePred (ordinary P U).root]

theorem solve_infeasible [Add R] [LinearOrder R] [AddLeftMono R] [AddRightMono R]
    (hε : 0 < ε) (hε' : ε ≤ 1) (f : OrdinaryTuple P U → R)
    (ts : List (OrdinaryTuple P U)) (hall : ∀ t, t ∈ ts) :
    ((ordinary P U).solve f ts).answer = none ↔ ¬ ∃ x, P.Accepted x := by
  rw [Flow.System.solve_none_iff _ _ _ hall]
  apply not_congr
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨x,hx,_⟩ := sound hy
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,_⟩ := exact_shift P U hε hε' hx (Nat.two_pow_pos U.H)
    exact ⟨y,hy⟩

/-- With letter payments alone all accepted words are represented
exactly, irrespective of how many permitted shifts encode them. -/
theorem solve_letters (hε : 0 < ε) (hε' : ε ≤ 1) (f : Fin n → A → ℝ)
    (ts : List (OrdinaryTuple P U)) (hall : ∀ t, t ∈ ts)
    {z : Flow.Tree (OrdinaryTuple P U)} {a : ℝ}
    (ho : ((ordinary P U).solve (emit f) ts).answer = some (z,a)) :
    ∃ x : Word n A, P.Accepted x ∧ Scale.permitted P U x (erase z) ∧
      (∀ g, z.total (emit g) = ∑ i, g i (x i)) ∧ (∑ i, f i (x i)) = a ∧
      ∀ w, P.Accepted w → ∑ i, f i (w i) ≤ a := by
  obtain ⟨_,ha,hm,x,hx,hp,hc⟩ := solve_result (emit f) ts hall ho
  rw [Flow.Tree.score_real,hc] at ha
  refine ⟨x,hx,hp,hc,ha,?_⟩
  intro w hw
  obtain ⟨T,ht,_⟩ := Scale.exact_tree P U w hε hε' (Nat.two_pow_pos U.H)
  obtain ⟨y,hy,_,he⟩ := complete (X := integerTable P U) (H := U.H) (δ := ε/8)
    (T := T) (Scale.digits_pos hε hε') hw ht
  simpa only [Flow.Tree.score_real,he] using hm y hy

end Reduced
end Ordinary
end IntervalSums
