/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairAddressRealize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A paired list with just one nonempty child

Both orientations of a gap use the first outgoing port of the decorated
grammar. It receives the whole interval. The second list is padded and
its name has probability zero. The zero-arc continuation at an ordinary
leaf has no child tag and is excluded here.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.PairAddress
open Classical Flow Flow.System Layout Draw Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {n H d : ℕ} {A S J D X B F : Type} {P : Instance n A S J D}
    {Y : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {w : Tuple P Y δ H d W} {s a : State n H d S B}
    {x : Flow.Tree (Tuple P Y δ H d W)}
    (hk : kids w = .unary a) (ha : a.2 ≠ none)

include hk ha in
theorem unary_geometry :
    a.1.lo = (src w).1.lo ∧ a.1.hi = (src w).1.hi ∧
      (src w).1.level.val = a.1.level.val + 1 := by
  obtain ⟨⟨⟨⟨u,m,k⟩,hr⟩,f,p,r⟩,hx⟩ := w
  change Ordinary.Rule _ _ _ u m k at hr
  change Extra W u m k f p r at hx
  change pair p r k = .unary a at hk
  change a.1.lo = u.lo ∧ a.1.hi = u.hi ∧ u.level.val = a.1.level.val + 1
  cases hr with
  | stop | split => cases hk
  | step => cases hx; cases hk; exact (ha rfl).elim
  | left v h l r | right v h l r => cases hk; exact ⟨l,r,h⟩

variable {m q t l : ℕ} {I C : Type} (R : PairAddress P X) [Fintype D]

def solo (u : Ordinary.State n H d S) (j : Bool) : Law X :=
  if j then Law.pure R.empty else R.localLaw u

theorem solo_normal (u : Ordinary.State n H d S) (j : Bool) : (R.solo u j).Normal := by
  cases j
  · exact R.law_normal _ _
  · simp [solo,Law.Normal]

variable [Fintype X]

theorem solo_iid (u : Ordinary.State n H d S)
    {T U : Type} [Fintype T] [DecidableEq T] (code : X → U) (g : (T → U) → ℝ) :
    ((((Law.pure false).bind (R.solo u)).map code).iid T).avg g =
      (((R.localLaw u).map code).iid T).avg g := by
  rw [← Law.iid_map, ← Law.iid_map]
  apply Law.eq_independent _ (fun _ => R.localLaw u)
  intro k
  exact (Law.independent_prod (fun _ : T => (Law.pure false).bind (R.solo u)) k).trans
    (Finset.prod_congr rfl fun _ _ => by simp [solo])

variable [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (f : Port → F) (ht : t+1 ≤ m)
    (tag : State n H d S B → F)
    (htags : ∀ i u, (grammar P Y δ H d W).port w i = some u → tag u = f i)

include hk ha htags in
theorem unary_agree (o : (I ⊕ C) ≃ Fin (slots q t l)) (code : X → PairMarked X q l)
    (i : Port) (u : State n H d S B) (hi : (grammar P Y δ H d W).port w i = some u)
    (g : Wire F X m q l → ℝ) :
    ((Wire.store f ht o).report (Law.pure false) (R.solo (src w).1) code i).avg g =
      (R.wire ((src w).1.level.val+t) tag code u).avg g := by
  obtain ⟨hl,hr,hd⟩ := unary_geometry hk ha
  have hn : (Law.pure false).Normal := by simp [Law.Normal]
  rw [wire,htags i u hi]
  cases i with
  | source =>
    have hu : src w = u := Option.some.inj hi
    subst u
    simp only [Nat.add_sub_cancel_left,listAt,dif_pos (Nat.le_of_succ_le ht)]
    by_cases h : t = 0
    · rw [if_pos h,Law.pure_avg]
      exact Wire.start f ht o _ _ code h hn (R.solo_normal _) g
    rw [if_neg h,Wire.incoming f ht o _ _ code h hn (R.solo_normal _)]
    exact R.solo_iid _ code (fun y => g (Wire.send (f .source) (Nat.le_of_succ_le ht) y))
  | left =>
    have hu : a = u := by simpa [System.port,grammar,hk] using hi
    subst u
    have he : (src w).1.level.val+t-a.1.level.val = t+1 := by omega
    simp only [he,listAt,dif_pos ht, Nat.succ_ne_zero, if_false,localLaw,hl,hr]
    rfl
  | right => simp [System.port,grammar,hk] at hi

variable {k r e : ℕ} {Ω K M : Type} {L : Layout n m k r e Ω K}
    [Fintype F] [∀ j, Nonempty (I ↪ Child q t l j)]
    (p : PairInputs L X I C q t l) (ω : Ω) (pack : PairRecord X I C q t l → M)

def realizeUnary :=
  p.realize ω (Law.pure false) (R.solo (src w).1)
    (by simp [Law.Normal]) (R.solo_normal _) (Wire.store f ht p.u)
    (grammar P Y δ H d W) w pack
    (R.wire ((src w).1.level.val+t) tag (p.code ω))
    (R.wire_normal _ _ _) (R.unary_agree hk ha f ht tag htags p.u (p.code ω))

def realizeUnaryAt [DecidableEq (Tuple P Y δ H d W)]
    (hx : (grammar P Y δ H d W).Valid s x) (hw : 0 < x.count w) :=
  R.realizeUnary hk ha f ht (extend w f) (extend_eq hx hw f) p ω pack

end
end IntervalSums.Upper.NamedKey.GridFit.PairAddress
