/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapBase

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The invariant along a scan

The store contains no exact load. The load and its division between the
two directions are witnesses in the proof of reachability.
-/
namespace IntervalSums.Adaptive.Cap

variable {n : ℕ} (P : Config n)

def Config.cell : Cell := ⟨1,2^P.h⟩

theorem Config.fits : P.cell.Fits P.h := Nat.add_comm _ _

theorem Config.sub : (Cell.mk 1 n).Sub P.cell := ⟨le_rfl,P.fit⟩

def Good (w : Batch) : Prop :=
  w.b ≤ P.T ∧ ∀ d, (w.side d).Valid P.C P.h ∧ ∀ e, (w.side d).top e ≤ P.T

abbrev Store := {w : Batch // Good P w}

def pack (v : View) : Batch := ⟨v,.zero,0⟩

theorem good_pack {v : View} (g : v.Valid P.C P.h) (t : ∀ e, v.top e ≤ P.T) :
    Good P (pack v) := by
  refine ⟨Nat.zero_le _, fun d => ?_⟩
  cases d
  · exact ⟨g,t⟩
  · exact ⟨View.zero_valid _ _,by simp [Batch.side,pack,View.zero,View.top]⟩

def empty : Store P :=
  ⟨pack .zero,good_pack P (View.zero_valid ..) (by simp [View.zero,View.top])⟩

def Ready (K : Cell) (p : Option ℕ) (w : Batch) (f : ℕ → ℕ) : Prop :=
  match p with
  | none => ∃ a : Load, w.l.Tracks P.cell K a ∧
      ∀ z, K.Has z → a true z + a false z = f z
  | some j => w.Inv P.C P.h P.T ∧ f j ≤ w.b ∧ w.b ≤ f j + P.C*P.h ∧
      ∃ a : Bool → Load, w.Tracks P.cell K j a ∧
      ∀ d z, Batch.Towards K j d z → a d true z + a d false z = f z

theorem ready_empty (K : Cell) : Ready P K none (empty P).val (fun _ => 0) :=
  ⟨_,View.tracks_zero _ _,fun _ _ => rfl⟩

namespace Cmd

def step (c : Cmd) (K : Cell) (w : Batch) : Batch :=
  match c with
  | start j => w.l.openAt P.cell K j
  | add j I k => w.send P.cell P.C P.h j I k
  | finish _ => w

/-- After a finish, a particular child sees only its own record. -/
def pass (c : Cmd) (L : Cell) (w : Batch) : Batch :=
  match c with
  | finish j => pack (w.side (decide (j < L.a)))
  | _ => w

variable {P} {K L : Cell} {p q : Option ℕ} {w : Batch} {f : ℕ → ℕ} {c : Cmd}

theorem good_pass (g : Good P w) (c : Cmd) (L : Cell) :
    Good P (c.pass L w) := by
  cases c with
  | finish j =>
    have h := g.2 (decide (j < L.a))
    exact good_pack P h.1 h.2
  | _ => exact g

theorem Form.mem (form : c.Form K p) : K.Has c.pivot := by
  cases c with
  | add _ _ _ => exact form.2.1.of_sub form.2.2
  | _ => exact form.2

theorem Form.zero (form : c.Form K p) {z : ℕ} (hz : atK K z = 0) : c.weight z = 0 := by
  cases c with
  | add _ I _ =>
    have hn : ¬I.Has z := fun a => by simp [atK,a.of_sub form.2.2] at hz
    exact if_neg hn
  | _ => rfl

theorem done_pos {z : ℕ} (h : 0 < c.done z) : z = c.pivot := by
  cases c <;> simp [done,pivot] at *
  split at h <;> omega

/-- The pivot counter encloses the *exact* load after this command,
including insertions that are singletons and reach neither child. -/
theorem bounds (form : c.Form K p) (g : Good P w) (a : Ready P K p w f) :
    let j := c.pivot
    f j + c.weight j ≤ (c.step P K w).b ∧
    (c.step P K w).b ≤ f j + c.weight j + P.C*P.h := by
  cases c with
  | start j =>
    rcases form with ⟨rfl,hj⟩
    obtain ⟨l,tr,e⟩ := a
    have r := View.guarantee (g.2 false).1 P.fits tr hj
    rw [e j hj] at r
    exact r
  | add j I k =>
    rcases form with ⟨rfl,hj,_⟩
    obtain ⟨_,u,v,_⟩ := a
    simp only [pivot,weight,if_pos hj,step,Batch.send]
    omega
  | finish j =>
    rcases form with ⟨rfl,_⟩
    exact ⟨a.2.1,a.2.2.1⟩

theorem good_step (form : c.Form K p) (g : Good P w) (a : Ready P K p w f)
    (b : (c.step P K w).b ≤ P.T) : Good P (c.step P K w) := by
  have inv : (c.step P K w).Inv P.C P.h P.T := by
    cases c with
    | start j => exact Batch.opened (g.2 false).1 P.fits form.2 (g.2 false).2
    | add j I k =>
      rcases form with ⟨rfl,_⟩
      exact Batch.send_inv a.1 _ _ _ _
    | finish j =>
      rcases form with ⟨rfl,_⟩
      exact a.1
  exact ⟨b,fun d => ⟨(inv d).1,Batch.bounds inv b d⟩⟩

/-- Maintain the directional witnesses while moving to any child. -/
theorem advance (form : c.Form K p) (g : Good P w) (a : Ready P K p w f)
    (s : K.Sub P.cell) (ch : c.Child K L q) :
    Ready P L q (c.pass L (c.step P K w)) (fun z => f z + c.weight z) := by
  have r := bounds form g a
  cases c with
  | start j =>
    rcases form with ⟨rfl,hj⟩
    rcases ch with ⟨rfl,rfl⟩
    obtain ⟨l,tr,e⟩ := a
    exact ⟨Batch.opened (g.2 false).1 P.fits hj (g.2 false).2,r.1,r.2,
      fun _ => l,Batch.open_tracks (g.2 false).1 P.fits tr,fun _ z hz => e z hz.1⟩
  | add j I k =>
    rcases form with ⟨rfl,hj,sub⟩
    rcases ch with ⟨rfl,rfl⟩
    obtain ⟨inv,_,_,l,tr,e⟩ := a
    refine ⟨Batch.send_inv inv _ _ _ _,r.1,r.2,_,Batch.tracks_send inv P.fits s hj sub tr k,?_⟩
    intro d z hz
    have eq := e d z hz
    cases d <;> simp [Batch.addLoad,weight] <;> omega
  | finish j =>
    rcases form with ⟨rfl,_⟩
    rcases ch with ⟨rfl,child⟩
    obtain ⟨_,_,_,l,tr,e⟩ := a
    exact ⟨l (decide (j < L.a)),fun d z hz => tr _ d z (child z hz),
      fun z hz => e _ z (child z hz)⟩

end Cmd
end IntervalSums.Adaptive.Cap
