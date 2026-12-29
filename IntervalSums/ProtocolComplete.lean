/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Honest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Every permitted tree has exactly the intended price

The annotations need not be unique. For a fixed tree their total is.
-/
namespace IntervalSums.Protocol
open Packets Geometry Prices Marks Finset
noncomputable section

variable {n H m : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ)

def Present (e a l : ℕ) (T : Tree) : Option (Tag n m) → Prop
  | none => T = .gap
  | some t => Honest P L X w e a l t

variable {P L X w} {e a l s u k δ : ℕ} {T Y Z : Tree} {b : Tag n m}
    {x y : Option (Tag n m)}

theorem present_update {bit : Bool} (hb : Honest P L X w (e+1) a l b)
    (hx : Present P L X w e (2*a+bit.toNat) s T x) : update b bit x := by
  cases x with
  | none => trivial
  | some t =>
    rw [Present] at hx
    rw [update,hb.turns,Turns.descend_eq]
    exact hx.turns

theorem present_relay {r bit : ℕ} (hbit : bit ≤ 1) (hb : Honest P L X w (e+1) a l b)
    (hx : Present P L X w e (2*a+bit) r T x)
    (hv : live m (e+1) k δ) (hf : δ+1 ≤ k+(m-k/2)) (p : Fin 96) (i : Fin 3)
    (ht : ((task P L w b (e+1) l k δ p i).down e bit).holds T e r u) :
    relay P L w e r u k δ p i ((task P L w b (e+1) l k δ p i).down e bit) x := by
  cases x with
  | none =>
    rw [Present] at hx
    rw [hx] at ht
    exact ht
  | some t => exact hb.matches_child hbit hx hv hf p i

theorem honest_step (hc : X.Canonical (.node s Y Z) (e+1) a l u) (hl : l < u)
    (hb : Honest P L X w (e+1) a l b)
    (hx : Present P L X w e (2*a) l Y x) (hy : Present P L X w e (2*a+1) s Z y) :
    step P L w e l s u b x y := by
  refine ⟨hb.opens hc hl,present_update hb hx,present_update hb hy,?_⟩
  intro k δ hv p i
  obtain ⟨ht,hh⟩ := (Demand.split_iff ..).mp (hb.correct hc hl k δ hv p i)
  refine ⟨ht,fun hf => ?_⟩
  obtain ⟨h0,h1⟩ := hh hf
  have hd : δ+1 ≤ k+(m-k/2) := by
    change 0 < k+(m-k/2)-δ at hf
    omega
  exact ⟨present_relay (bit := 0) (by decide) hb hx hv hd p i h0,
    present_relay (bit := 1) (by decide) hb hy hv hd p i h1⟩

theorem label (P : Instance n A S I D) (L : Levels I H) (w : D → ℝ) (m : ℕ)
    (hn : 0 < n) (hc : X.Canonical T e a l u) (hs : T.Shape e l u) :
    ∃ x v, Present P L X w e a l T x ∧ (rules P L w m).Annotated T e l u x v := by
  induction T generalizing e a l u with
  | gap =>
    rw [Tree.Shape] at hs
    subst u
    exact ⟨none,0,rfl,.gap⟩
  | leaf =>
    cases e with
    | succ e => simp [Tree.Shape] at hs
    | zero =>
      rw [Tree.Shape] at hs
      obtain ⟨b,hb⟩ := choose_tag P L w m hn hc hs
      exact ⟨some b,_,hb,.leaf hs ⟨hb.opens hc hs,hb.correct hc hs⟩⟩
  | node s Y Z ihL ihR =>
    cases e with
    | zero => simp [Tree.Shape] at hs
    | succ e =>
      rw [Tree.Shape] at hs
      obtain ⟨hl,_,_,hsL,hsR⟩ := hs
      obtain ⟨b,hb⟩ := choose_tag P L w m hn hc hl
      obtain ⟨x,v,hx,ht⟩ := ihL hc.children.1 hsL
      obtain ⟨y,z,hy,hz⟩ := ihR hc.children.2 hsR
      exact ⟨some b,_,hb,.node hl (honest_step hc hl hb hx hy) ht hz⟩

theorem complete (P : Instance n A S I D) (L : Levels I H) (w : D → ℝ) (m : ℕ)
    (hn : 0 < n) {ε : ℝ} {a : ℕ → ℕ}
    (hp : Tree.Permitted (Scale.digits ε) (ε/8) a n H T) :
    (rules P L w m).Accepts T n H (T.foldWith (treePrice P L w m) (H+1) 0 0 (n+1)) := by
  have hc := (Scale.decoded hp).canonical_root (hp.1.valid 0) (fun _ => rfl)
  obtain ⟨x,v,hx,hv⟩ := label P L w m hn hc hp.1
  cases x with
  | none =>
    rw [Present] at hx
    have hs := hp.1
    simp [hx,Tree.Shape] at hs
  | some b =>
    rw [Present] at hx
    have ht : (rules P L w m).Accepts T n H v := ⟨b,hx.turns,hv⟩
    rwa [← sound ht]

theorem accepts_iff (P : Instance n A S I D) (L : Levels I H) (w : D → ℝ) (m : ℕ)
    (hn : 0 < n) {ε : ℝ} {a : ℕ → ℕ}
    (hp : Tree.Permitted (Scale.digits ε) (ε/8) a n H T)
    (c : Fin n → A → ℝ) (x : Word n A) (v : ℝ) :
    (rules P L w m).Accepts T n H v ↔ Optimization.penalized P w c L m x (Scale.decoded hp) =
      (∑ i, c i (x i)) + (∑ d, w d * Rounding.Layout.base P d) + v := by
  rw [tree_balance P L w m hp c x,add_right_inj]
  exact ⟨fun h => (sound h).symm,fun he => he ▸ complete P L w m hn hp⟩

end
end IntervalSums.Protocol
