/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleOps
public import IntervalSums.MachineRatPTTicks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling both directions of the change of scale

All arithmetic, including the two ceilings, uses binary rational fields.
For each height we filter the candidate lengths and keep their maximum.
The program receives lists of weighted endpoints. There is no input
of precomputed partial sums, thresholds, or grid tests.
-/
namespace IntervalSums.AdaptiveScale
open Machine

variable {ι : Type} {R n k j : ι → ℕ} {x : ι → Tape}
    {L δ s t : ι → ℚ} {v : ι → Side}

theorem width_pt (h : PT R x (fun i => (v i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i)))
    (hs : PT R x (fun i => ratField (s i))) (ht : PT R x (fun i => ratField (t i)))
    (hn : PT R x (fun i => field (n i))) (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => field (width ((v i).value (L i) (δ i) (s i) (t i))
      ((v i).cuts (n i)) (j i))) := by
  have hc := cuts_pt h hn
  let idx := fun w : StepIndex (fun i => (v i).cuts (n i)) => w.1
  have z := hc.localInput
  have h1 : PT (fun w => R (idx w))
      (fun w => Frame.encode (field (record (fun i => (v i).cuts (n i)) w)) (x w.1))
      (fun _ => field 1) := PT.const z.input _
  have f := value_pt (z.right.comp (h.pull idx)) (z.right.comp (hl.pull idx))
    (z.right.comp (hd.pull idx)) (z.right.comp (hs.pull idx)) (z.right.comp (ht.pull idx))
    (z.left.subNat h1)
  exact longest_pt (hc.filterTable
    (fun i r => decide (j i < (v i).value (L i) (δ i) (s i) (t i) (r-1)))
    ((z.right.comp (hj.pull idx)).ltNat f))

theorem send_pt (h : PT R x (fun i => (v i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i)))
    (hs : PT R x (fun i => ratField (s i))) (ht : PT R x (fun i => ratField (t i)))
    (hn : PT R x (fun i => field (n i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => table field ((v i).send (n i) (k i) (L i) (δ i) (s i) (t i))) := by
  have hr := Words.Lists.range_pt hk
  let idx := fun w : StepIndex (fun i => List.range (k i)) => w.1
  have z := hr.localInput
  have f := width_pt (z.right.comp (h.pull idx)) (z.right.comp (hl.pull idx))
    (z.right.comp (hd.pull idx)) (z.right.comp (hs.pull idx)) (z.right.comp (ht.pull idx))
    (z.right.comp (hn.pull idx)) z.left.countNat
  exact hr.mapTable (f := field)
    (fun i => width ((v i).value (L i) (δ i) (s i) (t i)) ((v i).cuts (n i))) f

def Increment.tape (i : Increment) : Tape :=
  Frame.encode (Frame.encode (table counted i.left) (table weighted i.minus))
    (Frame.encode (table counted i.right) (table weighted i.plus))

variable {c : ι → Code} {d : ι → Increment}

theorem update_pt (hc : PT R x (fun i => (c i).tape)) (h : PT R x (fun i => (d i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i)))
    (hs : PT R x (fun i => ratField (s i))) (ht : PT R x (fun i => ratField (t i)))
    (hn : PT R x (fun i => field (n i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => (update (n i) (k i) (L i) (δ i) (s i) (t i) (c i) (d i)).tape) := by
  unfold Increment.tape at h
  unfold Code.tape at hc
  have a : PT R x (fun i => (Side.mk (c i).left (d i).left (d i).minus).tape) :=
    hc.left.pair h.left
  have b : PT R x (fun i => (Side.mk (c i).right (d i).right (d i).plus).tape) :=
    hc.right.pair h.right
  exact (send_pt a hl hd hs ht hn hk).pair (send_pt b hl hd hs ht hn hk)

/-- The pivot query uses the two inherited profiles, two upper counts and
an exact pending batch total. -/
def query (n j : ℕ) (L δ s : ℚ) (c : Code) (p q b : ℕ) : ℚ :=
  δ*s*read c.left j + δ*s*read c.right (n-(j+1)) + s/L*(p+q+b : ℕ)

theorem query_pt {p q b : ι → ℕ} (hc : PT R x (fun i => (c i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i)))
    (hs : PT R x (fun i => ratField (s i))) (hn : PT R x (fun i => field (n i)))
    (hj : PT R x (fun i => field (j i))) (hp : PT R x (fun i => field (p i)))
    (hq : PT R x (fun i => field (q i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => ratField
      (query (n i) (j i) (L i) (δ i) (s i) (c i) (p i) (q i) (b i))) := by
  unfold Code.tape sequence at hc
  have h1 : PT R x (fun _ => field 1) := PT.const hc.input _
  have a := (read_pt hc.left hj).natRat
  have w := (read_pt hc.right (hn.subNat (hj.addNat h1))).natRat
  have e := hd.mulRat hs
  exact ((e.mulRat a).addRat (e.mulRat w)).addRat
    ((hs.divRat hl).mulRat ((hp.addNat hq).addNat hb).natRat)

/-- A zero record is initialized in time polynomial in its encoding length. -/
def zero (K : ℕ) : Code :=
  ⟨(List.range K).map (fun _ => 0),(List.range K).map (fun _ => 0)⟩

theorem zero_pt (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => (zero (k i)).tape) := by
  have h := Words.Lists.range_pt hk
  have g := h.mapTable (f := field) (fun _ _ => 0)
    (PT.const h.localInput.input (field 0))
  exact g.pair g

theorem zero_correct (K n : ℕ) : (zero K).represents K (.empty n) := by
  have h : Represents K (fun _ : Fin n => 0) ((List.range K).map (fun _ => 0)) := by
    refine ⟨by simp,?_,?_⟩
    · intro r hr
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
      exact Nat.zero_le _
    · intro j
      simp [read]
  exact ⟨h,h⟩

end IntervalSums.AdaptiveScale
