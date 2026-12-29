/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Readout
public import IntervalSums.GridHeader
public import IntervalSums.Decorated
public import IntervalSums.Demand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local annotation rules

A tag holds the recent turns, one grid header per active ancestor and
the specified subsequences of cell indices. Each node opens requests
for the meetings at its own height. It also checks the inherited ones.
-/
namespace IntervalSums.Protocol
open Packets Geometry Prices Marks Finset
noncomputable section

abbrev Tag (n m : ℕ) := Contents m × Headers n m × Fin (2^(2*Full.cap m))

variable {n H m : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) [Fintype D] (w : D → ℝ)

def getHeader (b : Tag n m) (k δ : ℕ) :=
  if hk : k < Full.cap m then
    if hd : δ < 2 * Full.cap m then b.2.1 ⟨k,hk⟩ ⟨δ,hd⟩ else none
  else none

def grid (b : Tag n m) (e l k δ : ℕ) :=
  gridRead P L w m e l k δ (getHeader b k δ)

def task (b : Tag n m) (e l k δ : ℕ) (p : Fin 96) (i : Fin 3) : Demand where
  z := Route.threshold (e+δ-k) (m-k/2) (pick k 0 p i)
  grid := grid P L w b e l k δ
  claimed := read e b.2.2.val b.1 k δ p i
  fuel := k+(m-k/2)-δ
  start := offset e δ b.2.2.val
  keys := pendingAt m k e δ b.2.2.val (pick k 0 p i)

def live (m e k δ : ℕ) : Prop :=
  k < Full.cap m ∧ k ≤ e+δ ∧ δ ≤ k+(m-k/2)

def correct (b : Tag n m) (T : Tree) (e l u : ℕ) :=
  ∀ k δ, live m e k δ → ∀ p i, (task P L w b e l k δ p i).holds T e l u

def opens (b : Tag n m) (e l u : ℕ) :=
  ∀ k < Full.cap m, k ≤ e → grid P L w b e l k 0 =
    readCell P (weight P L w (e-k)) (resolution m k) l (u-1)

def update (b : Tag n m) (bit : Bool) : Option (Tag n m) → Prop
  | none => True
  | some t => t.2.2 = Turns.descend b.2.2 bit

def relay (e l u k δ : ℕ) (p : Fin 96) (i : Fin 3) (g : Demand) : Option (Tag n m) → Prop
  | none => g.holds .gap e l u
  | some t => g.Matches (task P L w t e l k (δ+1) p i)

def step (e l s u : ℕ) (b : Tag n m) (x y : Option (Tag n m)) :=
  opens P L w b (e+1) l u ∧ update b false x ∧ update b true y ∧
  ∀ k δ, live m (e+1) k δ → ∀ p i,
    let g := task P L w b (e+1) l k δ p i
    g.localTest e l s u ∧ (0 < g.fuel →
      relay P L w e l s k δ p i (g.down e 0) x ∧
      relay P L w e s u k δ p i (g.down e 1) y)

def report (b : Tag n m) (e : ℕ) : Report := fun k => read e b.2.2.val b.1 k 0

def rules (m : ℕ) : Decorated.Rules (Tag n m) where
  root b := b.2.2 = Turns.memory _ 0
  leaf l u b := opens P L w b 0 l u ∧ correct P L w b .leaf 0 l u
  node h := step P L w (h-1)
  price e l u b := charge P L w m e l (u-1) (report b e) (Turns.memory _ b.2.2.val)

variable {P L w} {b : Tag n m} {T : Tree} {e l u a : ℕ}

theorem verified_price (ho : opens P L w b e l u) (hc : correct P L w b T e l u)
    (hu : 0 < u) (ha : b.2.2 = Turns.memory _ a) :
    (rules P L w m).price e l u b = treePrice P L w m T e a l u := by
  have he : Same m e (report b e) (inspect P L w m T e l (u-1)) := by
    intro k hk hke p i ν hν
    have h := hc k 0 ⟨hk,hke,Nat.zero_le _⟩ p i
    have h0 := (Route.packet_iff ..).mp h ν (by
      change ν ∈ pendingAt m k e 0 b.2.2.val (pick k 0 p i)
      simpa [pendingAt] using Nat.lt_succ_of_le hν)
    simp only [task,ho k hk hke,offset,Nat.add_zero,pow_zero,Nat.mod_one,
      zero_mul,Nat.sub_zero] at h0
    unfold inspect
    rw [Nat.sub_add_cancel hu]
    exact h0
  have hs : Turns.memory (Full.cap m) b.2.2.val = Turns.memory _ a := by
    rw [ha]
    exact Fin.ext (Turns.suffix (by omega : Full.cap m ≤ 2*Full.cap m) _)
  dsimp only [rules,treePrice]
  rw [hs]
  exact charge_congr P L w m _ _ _ he

def Good (P : Instance n A S I D) (L : Levels I H) (w : D → ℝ)
    (T : Tree) (e l u : ℕ) : Option (Tag n m) → Prop
  | none => T = .gap
  | some t => correct P L w t T e l u

def Here (a : ℕ) : Option (Tag n m) → Prop
  | none => True
  | some t => t.2.2 = Turns.memory _ a

theorem child_turn {bit : Bool} {x : Option (Tag n m)}
    (hb : b.2.2 = Turns.memory _ a) (hx : update b bit x) : Here (2*a+bit.toNat) x := by
  cases x with
  | none => trivial
  | some t =>
    rw [update,hb,Turns.descend_eq] at hx
    exact hx

theorem child_ok {k δ : ℕ} {p : Fin 96} {i : Fin 3} {g : Demand} {x : Option (Tag n m)}
    (hx : Good P L w T e l u x) (h : relay P L w e l u k δ p i g x)
    (hl : live m e k (δ+1)) : g.holds T e l u := by
  cases x with
  | none =>
    rw [Good] at hx
    rw [hx]
    exact h
  | some t =>
    rw [Good] at hx
    rw [relay] at h
    exact (h.iff ..).mpr (hx k _ hl p i)

theorem parent_ok {s : ℕ} {Y Z : Tree} {x y : Option (Tag n m)}
    (hs : step P L w e l s u b x y)
    (hx : Good P L w Y e l s x) (hy : Good P L w Z e s u y) :
    correct P L w b (.node s Y Z) (e+1) l u := by
  intro k δ hl p i
  rw [Demand.split_iff]
  obtain ⟨hloc,ht⟩ := hs.2.2.2 k δ hl p i
  refine ⟨hloc,fun hf => ?_⟩
  have hh : live m e k (δ+1) := by
    change 0 < k+(m-k/2)-δ at hf
    unfold live at hl ⊢
    omega
  exact ⟨child_ok hx (ht hf).1 hh,child_ok hy (ht hf).2 hh⟩

theorem sound_aux {x : Option (Tag n m)} {v : ℝ}
    (ht : (rules P L w m).Annotated T e l u x v) :
    Good P L w T e l u x ∧ ∀ j, Here j x →
      v = T.foldWith (treePrice P L w m) e j l u := by
  induction ht with
  | gap => exact ⟨rfl,fun _ _ => rfl⟩
  | @leaf l u b hlt ok =>
    change opens P L w b 0 l u ∧ correct P L w b .leaf 0 l u at ok
    refine ⟨ok.2,fun j hj => ?_⟩
    rw [Tree.foldWith,if_pos hlt]
    exact verified_price ok.1 ok.2 (by omega) hj
  | @node Y Z e l s u b x y v z hlt ok _ _ ihL ihR =>
    change step P L w e l s u b x y at ok
    have hc := parent_ok ok ihL.1 ihR.1
    refine ⟨hc,fun j hj => ?_⟩
    rw [Here] at hj
    rw [Tree.foldWith,if_pos hlt,verified_price ok.1 hc (by omega) hj,
      ihL.2 _ (child_turn hj ok.2.1),ihR.2 _ (child_turn hj ok.2.2.1)]
    rfl

theorem sound {v : ℝ} (ht : (rules P L w m).Accepts T n H v) :
    v = T.foldWith (treePrice P L w m) (H+1) 0 0 (n+1) := by
  obtain ⟨b,hb,h⟩ := ht
  exact (sound_aux h).2 0 hb

end
end IntervalSums.Protocol
