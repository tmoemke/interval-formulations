/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketWitness
public import IntervalSums.ListAccess

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joining witnessed packets across a sampled edge

The two witnesses can use different shifted words. The shared state
identifies the ordinary child interval, the common seed, the observation
token there, and the complete sheet. On each enabled role this identifies
all list entries in order, including both marks of every address.
-/
namespace IntervalSums.TurnRead.Physical.PacketWitness
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

private theorem forget_port {U V D W : Type} (G : System U V)
    (t : Ports.Tuple V D W) (i : Port) :
    ((Ports.system G D W).port t i).map Prod.fst = G.port t.1 i := by
  cases i <;> simp only [System.port,Ports.system] <;> cases G.kids t.1 <;> rfl

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {x y : Samples P V} {t u : PacketTuple P V hε hε' μ hμ weighted hn α raw W}
    (ht : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe x t)
    (hu : PacketWitness P V hε hε' μ hμ weighted hn weight α hk raw probe y u)
    (b : Bool)
    (he : (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw W)).port t (Wire.side b) =
      (Ports.system (TurnRead.base P V k) (CatalogueData.Note m M (Samples P V) × Sheet m Z)
      (Packet P V hε hε' μ hμ weighted hn α raw W)).port u .source)

local notation "plant" => installed P V hε hε' μ hμ weighted hn α raw
local notation "cat" => Installation.catalogue (plant)
local notation "trees" => pick P V k hε hε'
local notation "G₀" => TurnRead.base P V k
local notation "upperPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "lowerPacket" => Prod.snd (Prod.snd (Prod.snd (Prod.snd u)))
local notation "stateAt" => Decorated.src (Packet.tuple (lowerPacket))
local notation "note" => CatalogueData.stateNote (cat) trees G₀
local notation "sheet" => listSheet P V hε hε' μ hμ weighted hn weight α hk
local notation "sched" => localSchedule P V hε hε' μ hμ weighted hn weight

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
    sheet (upperPacket).tuple (upperPacket).context raw (upperPacket).transcript
      ⟨x,ht.occurs⟩ (Wire.side b) stateAt (ht.join_port hu b he) (upperPacket).records =
    sheet (lowerPacket).tuple (lowerPacket).context raw (lowerPacket).transcript
      ⟨y,hu.occurs⟩ .source stateAt rfl (lowerPacket).records := by
  have h := he
  rw [ht.port _ _ (ht.join_port hu b he),hu.port .source stateAt rfl] at h
  exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj h)).2).2

theorem join_matched (j : IncomingAt m id stateAt) :
    let a := upperPacket
    let d := lowerPacket
    let r := pickPort P V k hε hε' hk ⟨x,ht.occurs⟩ (Wire.side b) (ht.join_port hu b he) j
    let s := pickPort P V k hε hε' hk ⟨y,hu.occurs⟩ Port.source (u := stateAt) rfl j
    Envelope.Matched ((sched a.tuple a.context).portGate a.tuple r.val (Wire.side b))
      ((sched d.tuple d.context).portGate d.tuple s.val .source)
      (fun i : Child (q (distances P V m a.tuple) (level P V a.tuple) r.val)
          r.val.1.val r.val.2.2.val b => (a.records r).children ⟨b,i⟩)
      ((d.records s).source ∘ ((plant).sites d.tuple d.context |>.order s).symm) :=
  list_matched P V hε hε' μ hμ weighted hn weight α hk
    (lowerPacket).tuple (lowerPacket).context raw (lowerPacket).transcript ⟨y,hu.occurs⟩
    (lowerPacket).records (upperPacket).tuple (upperPacket).context (upperPacket).transcript
    ⟨x,ht.occurs⟩ (upperPacket).records b (ht.join_port hu b he) (ht.join_sheet hu b he) j

end
end IntervalSums.TurnRead.Physical.PacketWitness
