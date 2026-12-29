/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleTask

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying a packet at a gap, a leaf or a split

At a gap every surviving mark reads the left boundary. At a leaf the
start offset determines which position to use. At a split, only the
boundary marks are checked locally when the recursion has positive fuel.
-/
namespace IntervalSums.Machine
open Packets Marks

variable {ι : Type} {R e l j u : ι → ℕ} {x : ι → Tape} {g : ι → Demand}

theorem PT.eachMark (hg : PT R x (fun i => ScalePT.packet (g i))) (p : ι → ℕ → Prop)
    (test : ∀ {κ : Type} (ix : κ → ι) (a : κ → ℕ) (y : κ → Tape),
      PT (R ∘ ix) y (x ∘ ix) →
      PT (R ∘ ix) y (fun v => field ((g (ix v)).z (a v))) →
      PT (R ∘ ix) y (fun v => field ((g (ix v)).claimed (a v))) →
      TestsPT (R ∘ ix) y (fun v => p (ix v) (a v))) :
    TestsPT R x (fun i => ∀ a ∈ (g i).keys, p i a) := by
  unfold ScalePT.packet ScalePT.detail at hg
  have t := hg.right.right.right
  let k := fun i => (g i).keys.sort
  have b := t.localInput
  exact (t.everyRows p (test (fun j : StepIndex k => j.1) (record k) _
    b.right b.left.left b.left.right)).iffBit (by simp)

theorem PT.holdsGap (e u : ι → ℕ) (hg : PT R x (fun i => ScalePT.packet (g i)))
    (hl : PT R x (fun i => field ((g i).grid (l i)))) :
    TestsPT R x (fun i => (g i).holds .gap (e i) (l i) (u i)) := by
  apply (hg.eachMark (fun i a => (g i).claimed a = (g i).grid (l i)) ?_).iffBit
  · intro i
    rw [Demand.holds,Route.packet_iff]
    rfl
  · intro κ ix a y base _ c
    exact (c.decNatEq (base.comp (hl.pull ix))).truth

theorem PT.holdsLeaf (e : ι → ℕ) (hg : PT R x (fun i => ScalePT.packet (g i)))
    (hl : PT R x (fun i => field ((g i).grid (l i))))
    (hu : PT R x (fun i => field ((g i).grid (u i)))) :
    TestsPT R x (fun i => (g i).holds .leaf (e i) (l i) (u i)) := by
  apply (hg.eachMark (fun i a => (g i).claimed a =
    if (g i).z a ≤ (g i).start then (g i).grid (l i) else (g i).grid (u i)) ?_).iffBit
  · intro i
    simp only [Demand.holds,Route.packet_iff,Tree.locate,apply_ite _]
  · intro κ ix a y base z c
    unfold ScalePT.packet at hg
    have test := z.decNatLe (base.comp (hg.right.left.pull ix))
    exact (c.decNatEq (test.decNatIf (base.comp (hl.pull ix)) (base.comp (hu.pull ix)))).truth

def ScalePT.stop (g : Demand) (e l j u a : ℕ) : Prop :=
  (g.z a ≤ g.start → g.claimed a = g.grid l) ∧
  (g.z a = g.start + 2^e → g.claimed a = g.grid j) ∧
  (g.start + 2*2^e ≤ g.z a → g.claimed a = g.grid u)

def ScalePT.exhausted (g : Demand) (e l u a : ℕ) : Prop :=
  g.claimed a = if g.z a ≤ g.start then g.grid l else
    if g.start + 2^(e+1) ≤ g.z a then g.grid u else g.grid l

theorem ScalePT.local_iff (g : Demand) (e l j u : ℕ) :
    (if g.fuel = 0 then ∀ a ∈ g.keys, exhausted g e l u a
      else ∀ a ∈ g.keys, stop g e l j u a) ↔ g.localTest e l j u := by
  unfold Demand.localTest
  split
  · next h =>
    simp only [Demand.holds,Route.packet_iff,h,Tree.locate,exhausted,apply_ite g.grid]
  · rfl

theorem PT.checkLocal (hg : PT R x (fun i => ScalePT.packet (g i)))
    (he : PT R x (fun i => ticks (e i)))
    (hl : PT R x (fun i => field ((g i).grid (l i))))
    (hj : PT R x (fun i => field ((g i).grid (j i))))
    (hu : PT R x (fun i => field ((g i).grid (u i)))) :
    TestsPT R x (fun i => (g i).localTest (e i) (l i) (j i) (u i)) := by
  have info := hg
  unfold ScalePT.packet at info
  have s := info.right.left
  have zero := info.left.decNatEq (m := fun _ => 0) (PT.const hg.input _)
  have last := s.addNat (Words.Dimensions.tick_add he (b := fun _ => 1) (PT.const hg.input _)).powTwo
  have exhausted := hg.eachMark (fun i => ScalePT.exhausted (g i) (e i) (l i) (u i)) (by
    intro κ ix a y base z c
    have left := base.comp (hl.pull ix)
    have right := base.comp (hu.pull ix)
    have val := ((base.comp (last.pull ix)).decNatLe z).decNatIf right left
    exact (c.decNatEq ((z.decNatLe (base.comp (s.pull ix))).decNatIf left val)).truth)
  have mid := s.addNat he.powTwo
  have two : PT R x (fun _ => field 2) := PT.const he.input _
  have top := s.addNat (two.mulNat he.powTwo)
  have stop := hg.eachMark (fun i => ScalePT.stop (g i) (e i) (l i) (j i) (u i)) (by
    intro κ ix a y base z c
    have left := (z.decNatLe (base.comp (s.pull ix))).truth.impBit
      (c.decNatEq (base.comp (hl.pull ix))).truth
    have center := (z.decNatEq (base.comp (mid.pull ix))).truth.impBit
      (c.decNatEq (base.comp (hj.pull ix))).truth
    have right := ((base.comp (top.pull ix)).decNatLe z).truth.impBit
      (c.decNatEq (base.comp (hu.pull ix))).truth
    exact left.andBit (center.andBit right))
  apply (zero.ite exhausted stop).eq
  intro i
  dsimp only
  simp only [← ScalePT.local_iff,decide_eq_true_eq]
  split <;> rfl

end IntervalSums.Machine
