/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildWitness

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Agreement of seed, observations and marked lists across joined packets
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.PacketWitness
open Classical Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

private theorem forget_port {U V D W : Type} (G : System U V)
    (t : Ports.Tuple V D W) (i : Port) :
    ((Ports.system G D W).port t i).map Prod.fst = G.port t.1 i := by
  cases i <;> simp only [System.port,Ports.system] <;> cases G.kids t.1 <;> rfl

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt (k := k) (m := m) (M := M) P V μ hμ weighted hn α v w z W}
    {x y : Legal (TurnRead.base P V k)} {t u : PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W}
    (ht : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe x t)
    (hu : PacketWitness (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk probe y u)
    (b : Bool)
    (he : (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).port t (Wire.side b) =
      (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Legal (TurnRead.base P V k)) × Sheet m Z)
      (Packet (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)).port u .source)

local notation "plant" => installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "G₀" => TurnRead.base P V k
local notation "upperPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "lowerPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "stateAt" => Decorated.src (Packet.tuple (lowerPacket))
local notation "note" => CatalogueData.stateNote (cat) trees G₀
local notation "sheet" => listSheet P V μ hμ weighted hn weight α hk
local notation "sched" => localSchedule P V μ hμ weighted hn weight

include ht hu he

theorem join_port : (G₀).port (upperPacket).tuple (Wire.side b) = some stateAt := by
  have h := congrArg (Option.map Prod.fst) he
  rw [forget_port,forget_port,ht.tuple,hu.tuple] at h
  exact h

theorem join_note : note x (upperPacket).seed stateAt = note y (lowerPacket).seed stateAt := by
  rw [ht.port _ _ (ht.join_port hu b he),hu.port .source stateAt rfl] at he
  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj he)).2).1

theorem join_seed : (upperPacket).seed = (lowerPacket).seed :=
  congrArg Prod.fst (ht.join_note hu b he)

theorem join_token :
    ((cat).observations trees G₀ (lowerPacket).seed).token stateAt x =
      ((cat).observations trees G₀ (lowerPacket).seed).token stateAt y := by
  have h : ((cat).observations trees G₀ (upperPacket).seed).token stateAt x =
      ((cat).observations trees G₀ (lowerPacket).seed).token stateAt y :=
    congrArg Prod.snd (ht.join_note hu b he)
  rw [ht.join_seed hu b he] at h
  exact h

theorem join_sheet :
    sheet (upperPacket).tuple (upperPacket).context (upperPacket).transcript
      ⟨x,ht.occurs⟩ (Wire.side b) stateAt (ht.join_port hu b he) (upperPacket).records =
    sheet (lowerPacket).tuple (lowerPacket).context (lowerPacket).transcript
      ⟨y,hu.occurs⟩ .source stateAt rfl (lowerPacket).records := by
  have h := he
  rw [ht.port _ _ (ht.join_port hu b he),hu.port .source stateAt rfl] at h
  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2

theorem join_matched (j : IncomingAt m id stateAt) :
    let a := upperPacket
    let d := lowerPacket
    let r := pickPort P V k hk ⟨x,ht.occurs⟩ (Wire.side b) (ht.join_port hu b he) j
    let s := pickPort P V k hk ⟨y,hu.occurs⟩ Port.source (u := stateAt) rfl j
    Envelope.Matched ((sched a.tuple a.context).portGate a.tuple r.val (Wire.side b))
      ((sched d.tuple d.context).portGate d.tuple s.val .source)
      (fun i : Child (q (distances P V m a.tuple) (level P V a.tuple) r.val)
          r.val.1.val r.val.2.2.val b => (a.records r).children ⟨b,i⟩)
      ((d.records s).source ∘ ((plant).sites d.tuple d.context |>.order s).symm) :=
  list_matched P V μ hμ weighted hn weight α hk
    (lowerPacket).tuple (lowerPacket).context (lowerPacket).transcript ⟨y,hu.occurs⟩
    (lowerPacket).records (upperPacket).tuple (upperPacket).context (upperPacket).transcript
    ⟨x,ht.occurs⟩ (upperPacket).records b (ht.join_port hu b he) (ht.join_sheet hu b he) j

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets.PacketWitness
