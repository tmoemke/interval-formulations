/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLocal
public import IntervalSums.CutLayer
public import IntervalSums.CutUniformPaths

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A finite graph for the exact prefixes and the counter indices

Cut zero has a dummy transition. For every other transition, a local
equality enforces the increment of each exact prefix. The new table
indices are free. The local tests in CutLocal are priced on these
transitions, so failing a test never removes an edge from the graph.
-/

namespace IntervalSums.CutGraph
open CutLocal CutPaths

variable {V G Y C I D A : Type} {n h l B : ℕ}

/-- The input paths cover all legal streams of the original graph.
The increment at a physical step depends only on the chosen arc there. -/
structure Base (M : CutFormulation.Instance Y C I D A n h l) (V G : Type) where
  graph : Layered V G n
  arc : Y → Fin (n+1) → G
  legal : ∀ z, graph.Legal z ↔ ∃ y, arc y = z
  inc : Fin n → G → C → ℕ
  step : ∀ y c (j : Fin n), M.R y c (j.val+1) =
    M.R y c j.val + inc j (arc y j.succ) c

namespace Base
variable {M : CutFormulation.Instance Y C I D A n h l} (P : Base M V G)

/-- At the dummy step these conditions are imposed by the start test. -/
def update (j : Fin (n+1)) (e : Edge G C (M.g n) B) : Prop :=
  Fin.cases True (fun i => ∀ c,
    (e.2.2 c).1.val = (e.2.1 c).1.val + P.inc i e.1 c) j

def expand (B : ℕ) : Layered (V × State C (M.g n) B) (Edge G C (M.g n) B) n where
  src e := (P.graph.src e.1,e.2.1)
  dst e := (P.graph.dst e.1,e.2.2)
  start e := P.graph.start e.1 ∧ e.2.1 = e.2.2 ∧ ∀ c, (e.2.2 c).1.val = 0
  final e := P.graph.final e.1
  allowed j e := P.graph.allowed j e.1 ∧ P.update j e

theorem legal_transition (x : Expanded Y C n B) :
    (P.expand B).Legal (transition M P.arc x) := by
  obtain ⟨h0,ha,hj,hf⟩ := (P.legal (P.arc x.1)).mpr ⟨x.1,rfl⟩
  refine ⟨⟨h0,rfl,?_⟩,fun j => ⟨ha j,?_⟩,fun j => Prod.ext (hj j) ?_,hf⟩
  · intro c
    change (state M x 0 c).1.val = 0
    rw [prefix_eq M x c 0 (Nat.zero_le _),M.zero]
  · cases j using Fin.cases with
    | zero => exact True.intro
    | succ i =>
      simp only [update, Fin.cases_succ, transition, Fin.val_succ, Nat.add_sub_cancel]
      intro c
      rw [prefix_eq M x c _ i.isLt,prefix_eq M x c _ i.isLt.le]
      exact P.step _ _ _
  · change state M x j.val = state M x (j.val+1-1)
    rw [Nat.add_sub_cancel]

variable {stream : Fin (n+1) → Edge G C (M.g n) B}

theorem project (hs : (P.expand B).Legal stream) :
    P.graph.Legal (fun j => (stream j).1) :=
  ⟨hs.1.1,fun j => (hs.2.1 j).1,fun j => congrArg Prod.fst (hs.2.2.1 j),hs.2.2.2⟩

theorem join (hs : (P.expand B).Legal stream) (i : Fin n) :
    (stream i.castSucc).2.2 = (stream i.succ).2.1 :=
  congrArg Prod.snd (hs.2.2.1 i)

theorem increment (hs : (P.expand B).Legal stream) (i : Fin n) (c : C) :
    ((stream i.succ).2.2 c).1.val = ((stream i.castSucc).2.2 c).1.val +
      P.inc i (stream i.succ).1 c := by
  rw [P.join hs i]
  have hi := (hs.2.1 i.succ).2
  rw [update, Fin.cases_succ] at hi
  exact hi c

theorem prefix_eq_path (hs : (P.expand B).Legal stream) {y : Y}
    (hy : P.arc y = fun j => (stream j).1) (c : C) (j : Fin (n+1)) :
    ((stream j).2.2 c).1.val = M.R y c j.val := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero, M.zero]
    exact hs.1.2.2 c
  | succ i ih =>
    rw [P.increment hs i c, ih, Fin.val_succ, P.step y c i, hy]
    rfl


/-- Recover the path's freely selected list indices from the destinations. -/
def indices {N : ℕ} (s : Fin (n+1) → Edge G C N B) : Choice C n B :=
  fun c j => ((s j).2.2 c).2

theorem state_at (hs : (P.expand B).Legal stream) {y : Y}
    (hy : P.arc y = fun j => (stream j).1) (j : Fin (n+1)) :
    state M (y,indices stream) j.val = (stream j).2.2 := by
  funext c
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  refine Prod.ext (Fin.ext ?_) ?_
  · rw [prefix_eq M _ c _ hj]
    exact (P.prefix_eq_path hs hy c j).symm
  · simp [state, indices, min_eq_left hj]

theorem state_before (hs : (P.expand B).Legal stream) {y : Y}
    (hy : P.arc y = fun j => (stream j).1) (j : Fin (n+1)) :
    state M (y,indices stream) (j.val-1) = (stream j).2.1 := by
  cases j using Fin.cases with
  | zero => exact (P.state_at hs hy 0).trans hs.1.2.1.symm
  | succ i =>
    rw [Fin.val_succ,Nat.add_sub_cancel]
    exact (P.state_at hs hy i.castSucc).trans (P.join hs i)

theorem recover (hs : (P.expand B).Legal stream) {y : Y}
    (hy : P.arc y = fun j => (stream j).1) :
    transition M P.arc (y,indices stream) = stream := by
  funext j
  exact Prod.ext (congrFun hy j) (Prod.ext (P.state_before hs hy j) (P.state_at hs hy j))

/-- The locally constrained graph represents exactly all expanded paths. -/
theorem legal_iff (B : ℕ) (s : Fin (n+1) → Edge G C (M.g n) B) :
    (P.expand B).Legal s ↔ ∃ x : Expanded Y C n B, transition M P.arc x = s := by
  constructor
  · intro hs
    obtain ⟨y,hy⟩ := (P.legal _).mp (P.project hs)
    exact ⟨_,P.recover hs hy⟩
  · rintro ⟨x,rfl⟩
    exact P.legal_transition x


/-- The transition tuple retains all the choices, even at cut zero. -/
theorem indices_transition (x : Expanded Y C n B) :
    indices (transition M P.arc x) = x.2 := by
  funext c j
  simp [indices, transition, state, min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem transition_injective (B : ℕ) (hinj : Function.Injective P.arc) :
    Function.Injective (transition (B := B) M P.arc) := by
  intro x y he
  refine Prod.ext (hinj ?_) ?_
  · funext j
    exact congrArg Prod.fst (congrFun he j)
  · rw [← P.indices_transition x, ← P.indices_transition y, he]

variable [Fintype C]
open Finset

/-- For uniform approximation delete the transitions that fail any test. -/
def passing (B : ℕ) (T : Tables C I) :
    Layered (V × State C (M.g n) B) (Edge G C (M.g n) B) n :=
  { P.expand B with
    allowed := fun j e => (P.expand B).allowed j e ∧
      ∀ i, failuresAt M T j.val e.2.1 e.2.2 i = 0 }

theorem tests_iff (T : Tables C I) (x : Expanded Y C n B) :
    (∀ i, M.bad T x i = 0) ↔
      ∀ j : Fin (n+1), ∀ i, failuresAt M T j.val
        (state M x (j.val-1)) (state M x j.val) i = 0 := by
  constructor
  · intro hx j i
    have hi := hx i
    rw [bad_eq] at hi
    apply Nat.eq_zero_of_le_zero
    rw [← hi]
    exact single_le_sum (f := fun k : Fin (n+1) => failuresAt M T k.val
      (state M x (k.val-1)) (state M x k.val) i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  · intro hx i
    rw [bad_eq]
    exact sum_eq_zero fun j _ => hx j i

theorem passing_iff (B : ℕ) (T : Tables C I) (s : Fin (n+1) → Edge G C (M.g n) B) :
    (P.passing B T).Legal s ↔ ∃ x : M.Passing B T, transition M P.arc x.val = s := by
  constructor
  · intro hs
    have hs' : (P.expand B).Legal s :=
      ⟨hs.1,fun j => (hs.2.1 j).1,hs.2.2⟩
    obtain ⟨x,rfl⟩ := (P.legal_iff B s).mp hs'
    exact ⟨⟨x,(tests_iff T x).mpr fun j => (hs.2.1 j).2⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    have hs := P.legal_transition x.val
    exact ⟨hs.1,fun j => ⟨hs.2.1 j,(tests_iff T x.val).mp x.property j⟩,hs.2.2⟩

end Base

theorem card_vertices [Fintype V] [Fintype C] [DecidableEq C] {N : ℕ} :
    Fintype.card (V × State C N B) =
      Fintype.card V * ((N+1)*2^B)^Fintype.card C := by
  rw [Fintype.card_prod, card_state]

/-- Variables indexed by a layer and an edge, including the dummy layer. -/
theorem card_variables [Fintype G] [Fintype C] [DecidableEq C] {N : ℕ} :
    Fintype.card (Fin (n+1) × Edge G C N B) =
      (n+1) * (Fintype.card G * (((N+1)*2^B)^Fintype.card C)^2) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_edge]

end IntervalSums.CutGraph
