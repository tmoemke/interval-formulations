/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SavedDraw
public import IntervalSums.ListPlanFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The first list in a saved local experiment

A live role of depth zero uses the deterministic forecasts at its
verification key. The whole source array, ordered by slots, has the
product law of the corresponding marked address distribution. The
identity is local to the key and includes keys of zero mass.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M B : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

abbrev Ordered (a : R) :=
  Fin (slots (q k h (roles a)) (roles a).1.val (roles a).2.2.val) →
    PairMarked (p.X a) (q k h (roles a)) (roles a).2.2.val

variable [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)

private theorem one_coordinate {X : R → Type} (w : ∀ i, Law (X i))
    (hn : ∀ i, (w i).Normal) (a : R) (f : X a → ℝ) :
    (Law.together w).avg (fun z => f (z a)) = (w a).avg f := by
  let e : Unit ↪ R := ⟨fun _ => a,fun _ _ _ => Subsingleton.elim _ _⟩
  simpa [e] using Law.together_select w e hn (fun _ => f)

include hμ hv in
theorem ordered_avg (ω : Ω) (a : R) (f : p.Ordered a → ℝ) :
    (Law.together (p.draws μ v)).avg
      (fun z => f ((p.truth ω z a).source ∘ (p.order a).symm)) =
    ((((μ a).bind (v a)).map (p.code ω a)).iid
      (Fin (slots (q k h (roles a)) (roles a).1.val (roles a).2.2.val))).avg f := by
  refine (one_coordinate (p.draws μ v) (p.draws_normal μ v hμ hv) a
    (fun z => f ((p.pair ω a z).source ∘ (p.order a).symm))).trans ?_
  refine Eq.trans ?_ (Wire.reorder (((μ a).bind (v a)).map (p.code ω a))
    (Law.bind_normal (hμ a) (hv a)) (p.order a) f)
  exact Draw.pair_parent_law _ _ _ _ _ _ (p.order a) (μ a) (v a) (hv a)
    (fun y => f (y ∘ (p.order a).symm))

namespace Routing
variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    (other : ∀ b i, p.All → s.At b i) (probe : Probe p other M) (τ : Port → B)

local notation "observed" => Experiment.annotate (d.sample blank μ v hμ hv other probe) τ
local notation "reported" => reportTuple d blank other probe τ

/-- A stored array can be tested at any key constant on this experiment.
Only samples of nonzero mass need to predict the array's law. -/
theorem sample_start {Y : Type} [DecidableEq Y] (key : Ports.Tuple V (B × D) M → Y) (b : Y)
    (a : R) (read : Ports.Tuple V (B × D) M → p.Ordered a) (law : Law (p.Ordered a))
    (hk : ∀ z y r, key (reported z y r) = b)
    (hr : ∀ z y r, read (reported z y r) = (y a).source ∘ (p.order a).symm)
    (hl : ∀ ω, s.mass ω ≠ 0 → ∀ f,
      ((((μ a).bind (v a)).map (p.code ω a)).iid
        (Fin (slots (q k h (roles a)) (roles a).1.val (roles a).2.2.val))).avg f = law.avg f) :
    (observed).choices.Fixed key b read law := by
  intro ω f
  rw [sample_test,sample_test]
  simp only [hk,hr,if_true]
  by_cases hm : s.mass ω = 0
  · rw [hm,zero_mul,zero_mul,mul_zero]
  rw [p.ordered_avg μ v hμ hv ω a f,hl ω hm,
    Law.avg_const _ (Law.together_normal _ (p.draws_normal μ v hμ hv)),mul_one,mul_comm]

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n)
    [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))
    (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)
    (v : Choice P V k) (w : Key n m M)
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (vp : Picked P V k hε hε' v)
    (j : Reserved (distances P V m v) (level P V v))

local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight v w
local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => pick P V k hε hε'
local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α v w raw z
local notation "loc" => packetKey P V hε hε' μ hμ weighted hn α raw v w z
local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe
local notation "sizeAt" => q (distances P V m v) (level P V v) j.val

def forecastCode : Option Z → Draw.PairMarked (Option Z) sizeAt j.val.2.2.val :=
  Draw.pairCode
    (grid_at (Function.Embedding.refl _) _ _ _ j.property false)
    (grid_at (Function.Embedding.refl _) _ _ _ j.property true)
    (forecast P V hε hε' μ hμ weighted hn α v w z j.val false)
    (forecast P V hε hε' μ hμ weighted hn α v w z j.val true)
    (anchorCut P V μ hμ weighted v j.val false)
    (anchorCut P V μ hμ weighted v j.val true)

local notation "marks" => forecastCode P V hε hε' μ hμ weighted hn α v w z j

omit [Fintype Z] in
@[simp] theorem forecastCode_fst (a : Option Z) : (marks a).1 = a := rfl

def startLaw :=
  (((sched).address (src v) j.val).map marks).iid
    (Fin (slots sizeAt j.val.1.val j.val.2.2.val))

local notation "lawAt" => startLaw P V hε hε' μ hμ weighted hn weight α v w z j

theorem startLaw_normal : (lawAt).Normal :=
  Law.iid_normal _ (show (((sched).address (src v) j.val).map marks).Normal from
    ((sched).group (src v) j.val).law_normal _ _)

/-- The first list in canonical slot order. The fallback can only
be used away from this location. -/
def readStart (a : saved) :
    Fin (slots sizeAt j.val.1.val j.val.2.2.val) → Draw.PairMarked (Option Z) sizeAt j.val.2.2.val :=
  match a.read loc with
  | none => fun _ => marks none
  | some p => (p.2.1 j).source ∘ (Lengths.order sizeAt j.val.1.val j.val.2.2.val).symm

local notation "readAt" => readStart P V hε hε' μ hμ weighted hn α raw v w z j
local notation "makePacket" => savePacket P V hε hε' μ hμ weighted hn α raw v w z

omit [Fintype Z] in
theorem readStart_save (y : (joint).All) (r : ∀ i, (joint).Record i) (a : W) :
    readAt (makePacket y r a) =
      (r j).source ∘ (Lengths.order sizeAt j.val.1.val j.val.2.2.val).symm := by
  rw [readStart,savePacket_read]

omit [Fintype Z] in
theorem saveProbe_start (y : (joint).All) (r : ∀ i, (joint).Record i) (a : (probe v w z).A) :
    readAt ((lifted v w z).save y r a) = (r j).source ∘ ((joint).order j).symm :=
  readStart_save P V hε hε' μ hμ weighted hn α raw v w z j y r ((probe v w z).save y r a)

variable (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val) (hj : j.val.1.val = 0)
local notation "sides" => sideLaw P V hε hε' μ hμ weighted hn weight v w
local notation "valuesAt" => valueLaw P V hε hε' μ hμ weighted hn weight v w

include hk vp live hj in
theorem startLaw_avg (ω : Samples P V) (hz : ((cat).view trees v w z).mass ω ≠ 0)
    (f : (joint).Ordered j → ℝ) :
    ((((sides j).bind (valuesAt j)).map ((joint).code ω j)).iid
      (Fin (slots sizeAt j.val.1.val j.val.2.2.val))).avg f = (lawAt).avg f := by
  have he : (joint).code ω j = marks :=
    ((plant).reserved_code trees v w (fun t => anchorCut P V μ hμ weighted v t.val) z ω j).trans
      (reservedCode_start P V hε hε' μ hμ weighted hn v w ω hk weight α raw z hz j live hj)
  rw [he]
  exact (sched).port_incoming v j.val (picked_occurs P V k hε hε' vp) marks f

local notation "grammarAt" => TurnRead.base P V k
local notation "runs" => listRun P V hε hε' μ hμ weighted hn weight α hk raw lifted
local notation "location" => PacketKey P V hε hε' μ hμ weighted hn α raw
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "savedTuple" => Ports.Tuple (Choice P V k) (envAt) (saved)

abbrev packetStart (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) (t : savedTuple) :=
  readStart P V hε hε' μ hμ weighted hn α raw c.1 (c.2.2.1,c.2.1) c.2.2.2 r t.2.2.2.2

abbrev packetStartLaw (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1)) :=
  startLaw P V hε hε' μ hμ weighted hn weight α c.1 (c.2.2.1,c.2.1) c.2.2.2 r

local notation "sourceAt" => packetStart P V hε hε' μ hμ weighted hn α raw (W := W)
local notation "startAt" => packetStartLaw P V hε hε' μ hμ weighted hn weight α raw

include vp live hj in
theorem probeStart :
    ((cat).annotated trees grammarAt runs v w.2 ⟨w.1,z⟩).choices.Fixed
      (fun t => t.2.2.2.2.location) loc (fun t => readAt t.2.2.2.2) lawAt := by
  unfold CatalogueData.annotated listRun runAt
  rw [dif_pos vp]
  let d := listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw z vp
  have hc := Parallel.Routing.sample_start (p := joint) sides valuesAt
    (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
    (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
    d (fun _ => none)
    (fun b i _ => (plant).other trees v w z b i) (lifted v w z)
    ((cat).portNote trees grammarAt v w.2 ⟨w.1,z⟩)
    (fun t => t.2.2.2.2.location) loc j (fun t => readAt t.2.2.2.2) lawAt
    (fun _ _ _ => rfl)
    (saveProbe_start P V hε hε' μ hμ weighted hn α raw probe v w z j)
    (startLaw_avg P V hε hε' μ hμ weighted hn weight α hk raw v w z vp j live hj)
  exact hc

theorem packet_start_local (c : location)
    (r : Reserved (distances P V m c.1) (level P V c.1))
    (hl : (localSchedule P V hε hε' μ hμ weighted hn weight
      c.1 (c.2.2.1,c.2.1)).live (src c.1) r.val) (hr : r.val.1.val = 0)
    (v : Choice P V k) (vp : Picked P V k hε hε' v)
    (b : PhysicalSeeds m M) (a : (cat).Key v b) :
    ((cat).annotated trees grammarAt runs v b a).choices.Fixed
      (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r) := by
  by_cases e : (⟨v,b,a⟩ : location) = c
  · subst c
    exact probeStart P V hε hε' μ hμ weighted hn weight α hk raw probe
      v (a.1,b) a.2 vp r hl hr
  · unfold CatalogueData.annotated listRun runAt
    rw [dif_pos vp]
    let w : Key n m M := (a.1,b)
    let d := listRouting P V hε hε' μ hμ weighted hn weight α hk v w raw a.2 vp
    have hc := d.sample_miss (fun _ => none)
      (sideLaw P V hε hε' μ hμ weighted hn weight v w)
      (valueLaw P V hε hε' μ hμ weighted hn weight v w)
      (sideLaw_normal P V hε hε' μ hμ weighted hn weight v w vp)
      (valueLaw_normal P V hε hε' μ hμ weighted hn weight v w)
      (fun p i _ => (plant).other trees v w a.2 p i)
      (lifted v w a.2) ((cat).portNote trees grammarAt v b a)
      (fun t => t.2.2.2.2.location) c (fun _ _ _ => e) (sourceAt c r) (startAt c r)
    exact hc

open Signed

theorem packet_start_fixed [Fintype A] [Fintype S] [Fintype W]
    (x₀ : Word n A) (score : savedTuple → ℝ)
    (c : location) (r : Reserved (distances P V m c.1) (level P V c.1))
    (hl : (localSchedule P V hε hε' μ hμ weighted hn weight
      c.1 (c.2.2.1,c.2.1)).live (src c.1) r.val) (hr : r.val.1.val = 0) :
    FixedLaw ((listPlan P V hε hε' μ hμ weighted hn weight α hk raw lifted x₀ score).jointLaw
      P ((cat).layout trees)) (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r) :=
  listPlan_fixed P V hε hε' μ hμ weighted hn weight α hk raw lifted x₀ score
    (fun t => t.2.2.2.2.location) c (sourceAt c r) (startAt c r)
    (packet_start_local P V hε hε' μ hμ weighted hn weight α hk raw probe c r hl hr)

end
end IntervalSums.TurnRead.Physical
