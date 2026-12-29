/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OrdinarySegment

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Constructing derivations bottom up

The distances for each occupied state belong to the small truncated
alphabet. A height-zero node is refined to its specified path even when
the path has no arcs.
-/
namespace IntervalSums.Ordinary
open Truncation
noncomputable section

variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    {h : ℕ} {l u : Fin (n+1)} {T : Marks.Tree}

structure Describes (π : Fin (n+1) → S) (T : Marks.Tree) (h : ℕ)
    (l u : Fin (n+1)) (s : State n H D S) : Prop where
  level : s.level.val = h
  low : s.lo = l
  high : s.hi = u
  first : s.first = π l
  last : s.last = π u
  gaps : s.boundary = distances D T h l.val (u.val+1)

theorem state_exists (π : Fin (n+1) → S) (hD : 0 < D) (hh : h ≤ H+1)
    (hlu : l.val ≤ u.val) (hs : T.Shape h l.val (u.val+1)) :
    ∃ s : State n H D S, Describes π T h l u s := by
  let z := T.decode h 0
  have hv := hs.valid 0
  have hb : z l.val < 2^h := by
    simpa [z] using (hv.bounds.2 l.val le_rfl (by omega)).2
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have g (a : ℕ) (ha : a < 2^h) : tau D a ∈ alphabet D H :=
    Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr (ha.trans_le hp),rfl⟩
  let s : State n H D S := ⟨⟨h,by omega⟩,l,u,π l,π u,
    ⟨tau D (z l.val),g _ hb⟩,
    ⟨tau D (2^h-1-z u.val),g _ (by have := Nat.two_pow_pos h; omega)⟩⟩
  refine ⟨s,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [distances_eq hD hv (by omega)]
  simp [s,State.boundary,z]

def Built (P : Instance n A S I Z) (X : Fin n → A → ℕ) (δ : ℝ)
    (H D : ℕ) (x : Word n A) (π : Fin (n+1) → S) (T : Marks.Tree) (h : ℕ)
    (l u : Fin (n+1)) :=
  ∃ (s : State n H D S) (y : Flow.Tree (Tuple P X δ H D)),
    Describes π T h l u s ∧ (grammar P X δ H D).Valid s y ∧
    erase y = T ∧ ∀ f, y.total (emit f) = segment x f l.val u.val

def Path (P : Instance n A S I Z) (x : Word n A) (π : Fin (n+1) → S) :=
  ∀ i : Fin n, P.transition i (π i.castSucc) (x i) (π i.succ)

namespace Built
variable {x : Word n A} {π : Fin (n+1) → S}

theorem stop {s : State n H D S} (hs : Describes π .leaf 0 l l s) :
    Built P X δ H D x π .leaf 0 l l := by
  have h : Rule P X δ s .stop .leaf :=
    .stop hs.level (hs.low.trans hs.high.symm) (hs.first.trans hs.last.symm) hs.gaps
  let t : Tuple P X δ H D := ⟨(s,.stop,.leaf),h⟩
  refine ⟨s,.leaf t,hs,.leaf t rfl,rfl,?_⟩
  intro f
  rw [segment_empty]
  rfl

theorem step (hπ : Path P x π) {s : State n H D S} (i : Fin n)
    (hlu : i.val < u.val) (hs : Describes π .leaf 0 i.castSucc u s)
    (hz : X i (x i) = 0) (hchild : Built P X δ H D x π .leaf 0 i.succ u) :
    Built P X δ H D x π .leaf 0 i.castSucc u := by
  obtain ⟨v,y,hv,hy,_,hc⟩ := hchild
  have h : Rule P X δ s (.take i (x i)) (.unary v) :=
    .step i (x i) v hs.level hs.low (by rwa [hs.high]) hs.gaps hv.level hv.low
      (hv.high.trans hs.high.symm) (hv.last.trans hs.last.symm)
      (by rw [hs.first,hv.first]; exact hπ i) hz
  let t : Tuple P X δ H D := ⟨(s,.take i (x i),.unary v),h⟩
  refine ⟨s,.unary t y,hs,.unary t rfl hy,rfl,?_⟩
  intro f
  rw [Flow.Tree.total,hc,Fin.val_castSucc,Fin.val_succ,segment_split x f i le_rfl hlu,
    segment_empty,zero_add]
  rfl

theorem leaf (hπ : Path P x π) (hD : 0 < D)
    (hlu : l.val ≤ u.val) (hz : ∀ i : Fin n, l.val ≤ i.val → i.val < u.val → X i (x i) = 0) :
    Built P X δ H D x π .leaf 0 l u := by
  induction hw : u.val - l.val using Nat.strong_induction_on generalizing l with
  | ind w ih =>
    obtain ⟨s,hs⟩ := state_exists π hD (Nat.zero_le (H+1)) hlu
      (show Marks.Tree.Shape .leaf 0 l.val (u.val+1) from by rw [Marks.Tree.Shape]; omega)
    rcases hlu.eq_or_lt with he|hl
    · have h : l = u := Fin.ext he
      subst l
      exact stop hs
    let i : Fin n := ⟨l.val,by omega⟩
    have hi : i.castSucc = l := Fin.ext rfl
    have hi' : i.val = l.val := rfl
    have hf : Built P X δ H D x π .leaf 0 i.succ u :=
      ih (u.val - i.succ.val) (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_succ]; omega)
        (fun j hj hj' => hz j (by rw [Fin.val_succ] at hj; omega) hj') rfl
    have h' : Describes π .leaf 0 i.castSucc u s := by rwa [hi]
    rw [← hi]
    exact step hπ i hl h' (hz i le_rfl hl) hf

theorem left {s : State n H D S} (hlu : l.val ≤ u.val)
    (hs : Describes π (.node (u.val+1) T .gap) (h+1) l u s)
    (hchild : Built P X δ H D x π T h l u) :
    Built P X δ H D x π (.node (u.val+1) T .gap) (h+1) l u := by
  obtain ⟨v,y,hv,hy,he,hc⟩ := hchild
  have hr : Rule P X δ s .left (.unary v) := by
    refine .left v (by rw [hs.level,hv.level]) (hv.low.trans hs.low.symm)
      (hv.high.trans hs.high.symm) (hv.first.trans hs.first.symm) (hv.last.trans hs.last.symm) ?_
    rw [hs.gaps,distances,← hv.gaps,hv.level]
    dsimp only
    rw [if_neg (by omega),if_pos rfl]
    rfl
  let t : Tuple P X δ H D := ⟨(s,.left,.unary v),hr⟩
  refine ⟨s,.unary t y,hs,.unary t rfl hy,?_,?_⟩
  · change Marks.Tree.node (s.hi.val+1) (erase y) .gap = _
    rw [hs.high,he]
  · intro f
    change 0 + y.total (emit f) = _
    rw [zero_add,hc]

theorem right {s : State n H D S} (hlu : l.val ≤ u.val)
    (hs : Describes π (.node l.val .gap T) (h+1) l u s)
    (hchild : Built P X δ H D x π T h l u) :
    Built P X δ H D x π (.node l.val .gap T) (h+1) l u := by
  obtain ⟨v,y,hv,hy,he,hc⟩ := hchild
  have hr : Rule P X δ s .right (.unary v) := by
    refine .right v (by rw [hs.level,hv.level]) (hv.low.trans hs.low.symm)
      (hv.high.trans hs.high.symm) (hv.first.trans hs.first.symm) (hv.last.trans hs.last.symm) ?_
    rw [hs.gaps,distances,← hv.gaps,hv.level]
    dsimp only
    rw [if_pos rfl,if_neg (by omega)]
    rfl
  let t : Tuple P X δ H D := ⟨(s,.right,.unary v),hr⟩
  refine ⟨s,.unary t y,hs,.unary t rfl hy,?_,?_⟩
  · change Marks.Tree.node s.lo.val .gap (erase y) = _
    rw [hs.low,he]
  · intro f
    change 0 + y.total (emit f) = _
    rw [zero_add,hc]

theorem split {s : State n H D S} {L R : Marks.Tree} (hπ : Path P x π)
    (i : Fin n) (hl : l.val ≤ i.val) (hu : i.val < u.val)
    (hs : Describes π (.node (i.val+1) L R) (h+1) l u s)
    (hL : Built P X δ H D x π L h l i.castSucc)
    (hR : Built P X δ H D x π R h i.succ u)
    (hp : passes δ (distances D L h l.val (i.val+1)).2
      (distances D R h (i.val+1) (u.val+1)).1 (X i (x i))) :
    Built P X δ H D x π (.node (i.val+1) L R) (h+1) l u := by
  obtain ⟨v,y,hv,hy,he,hc⟩ := hL
  obtain ⟨b,z,hb,hz,he',hc'⟩ := hR
  have hg := hv.gaps
  have hg' := hb.gaps
  rw [Fin.val_castSucc] at hg
  rw [Fin.val_succ] at hg'
  have hr : Rule P X δ s (.take i (x i)) (.split v b) := by
    refine .split i (x i) v b (by rw [hs.level,hv.level]) (hb.level.trans hv.level.symm)
      (hv.low.trans hs.low.symm) (hb.high.trans hs.high.symm) hv.high hb.low
      (hv.first.trans hs.first.symm) (hb.last.trans hs.last.symm)
      (by rw [hv.last,hb.first]; exact hπ i) ?_ ?_
    · rw [← hg,← hg'] at hp
      exact hp
    · rw [hs.gaps,distances,← hg,← hg']
      dsimp only
      rw [if_neg (by omega),if_neg (by omega)]
      rfl
  let t : Tuple P X δ H D := ⟨(s,.take i (x i),.split v b),hr⟩
  refine ⟨s,.split t y z,hs,.split t rfl hy hz,?_,?_⟩
  · change Marks.Tree.node (i.val+1) (erase y) (erase z) = _
    rw [he,he']
  · intro f
    rw [Flow.Tree.total,hc,hc',Fin.val_castSucc,Fin.val_succ,segment_split x f i hl hu]
    rfl

private theorem empty_gap {a : ℕ} (hs : T.Shape h a a) : T = .gap := by
  cases T <;> cases h <;> simp [Marks.Tree.Shape] at hs ⊢

theorem of_checked (hπ : Path P x π) (hD : 0 < D) (hh : h ≤ H+1)
    (hlu : l.val ≤ u.val) (hs : T.Shape h l.val (u.val+1))
    (hc : Checks D δ (steps X x) T h l.val (u.val+1)) :
    Built P X δ H D x π T h l u := by
  induction T generalizing h l u with
  | gap =>
    rw [Marks.Tree.Shape] at hs
    omega
  | leaf =>
    cases h with
    | succ h => simp [Marks.Tree.Shape] at hs
    | zero =>
      rw [Checks] at hc
      exact leaf hπ hD hlu (fun i hl hu => (steps_at i x).symm.trans
        (hc i.val hl (by omega)))
  | node j L R ihL ihR =>
    cases h with
    | zero => simp [Marks.Tree.Shape] at hs
    | succ h =>
      obtain ⟨s,hd⟩ := state_exists π hD hh hlu hs
      rw [Marks.Tree.Shape] at hs
      rw [Checks] at hc
      obtain ⟨_,hl,hu,hL,hR⟩ := hs
      obtain ⟨cL,cR,cp⟩ := hc
      by_cases hj : j = l.val
      · subst j
        have hgap := empty_gap hL
        subst L
        exact right hlu hd (ihR (by omega) hlu hR cR)
      by_cases hj' : j = u.val+1
      · subst j
        have hgap := empty_gap hR
        subst R
        exact left hlu hd (ihL (by omega) hlu hL cL)
      let i : Fin n := ⟨j-1, by omega⟩
      have hi : j = i.val+1 := by show j = j-1+1; omega
      have hv : l.val ≤ i.val := by omega
      have hw : i.val < u.val := by omega
      have hp := cp (by omega) (by omega)
      rw [hi] at hL hR cL cR hd hp ⊢
      rw [Nat.add_sub_cancel,steps_at] at hp
      exact split hπ i hv hw hd (ihL (by omega) (show l.val ≤ i.castSucc.val from hv) hL cL)
        (ihR (by omega) (show i.succ.val ≤ u.val from hw) hR cR) hp

end Built

/-- Every checked split tree for every accepted word has an ordinary
derivation, with exactly the specified rank tree after path erasure. -/
theorem complete {x : Word n A} (hD : 0 < D) (hx : P.Accepted x)
    (hp : Marks.Tree.Permitted D δ (steps X x) n H T) :
    ∃ y : Flow.Tree (Tuple P X δ H D), (grammar P X δ H D).Accepted y ∧
      erase y = T ∧ ∀ f, y.total (emit f) = ∑ i, f i (x i) := by
  obtain ⟨π,hi,hf,hπ⟩ := hx
  obtain ⟨s,y,hs,hy,he,hc⟩ := Built.of_checked (T := T) (X := X) (δ := δ)
    (H := H) (l := 0) (u := Fin.last n) (show Path P x π from hπ) hD le_rfl
    (Nat.zero_le _) hp.1 hp.2
  refine ⟨y,?_,he,fun f => ?_⟩
  · rw [Flow.System.Accepted,hy.top]
    exact ⟨⟨hs.level,hs.low,hs.high,by rwa [hs.first],by rwa [hs.last]⟩,hy⟩
  · simpa only [Fin.val_zero,Fin.val_last,segment_full] using hc f

end
end IntervalSums.Ordinary
