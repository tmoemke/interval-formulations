/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.InstalledPlan

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Saving the full local paired experiment

A private packet remembers the ordinary tuple, seed, short header and
verification transcript. At this key it stores all address draws, all
paired records and the private output of the original probe. Only the
paired lists and common observations are sent across ports.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Frame.finite

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V))

local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "watchAt" => watch P V hε hε' μ hμ weighted hn α
local notation "joint" => pairDraw P V hε hε' μ hμ weighted hn α
local notation "experiment" => probeAt P V hε hε' μ hμ weighted hn α

abbrev PacketKey := Σ v : Choice P V k, Σ b : PhysicalSeeds m M, (cat).Key v b

local notation "address" => PacketKey P V hε hε' μ hμ weighted hn α raw

abbrev packetDraw (a : address) := joint a.1 (a.2.2.1,a.2.1) raw a.2.2.2
local notation "atKey" => packetDraw P V hε hε' μ hμ weighted hn α raw

abbrev Payload (W : Type) (a : address) :=
  (atKey a).All × (∀ j, (atKey a).Record j) × W

local notation "body" => Payload P V hε hε' μ hμ weighted hn α raw

set_option genInjectivity false in
structure Packet (W : Type) where
  tuple : Choice P V k
  seed : PhysicalSeeds m M
  key : (cat).Key tuple seed
  draw : (joint tuple (key.1,seed) raw key.2).All
  records : ∀ j, (joint tuple (key.1,seed) raw key.2).Record j
  extra : W

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W

namespace Packet
variable {P V hε hε' μ hμ weighted hn α raw}

abbrev context (p : saved) : Key n m M := (p.key.1,p.seed)

abbrev transcript (p : saved) : (watchAt p.tuple p.context).Transcript := p.key.2

def location (p : saved) : address := ⟨p.tuple,p.seed,p.key⟩

def payload (p : saved) : body W p.location := (p.draw,p.records,p.extra)

def equiv : (saved) ≃ (Σ a : address, body W a) where
  toFun p := ⟨p.location,p.payload⟩
  invFun a := ⟨a.1.1,a.1.2.1,a.1.2.2,a.2.1,a.2.2.1,a.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype A] [Fintype S] [Fintype Z] [Fintype W] : Fintype (saved) :=
  Fintype.ofEquiv _ equiv.symm

/-- Recover the entire payload only at the requested key. -/
def read (p : saved) (a : address) : Option (body W a) :=
  if h : p.location = a then some (h ▸ p.payload) else none

theorem read_self (p : saved) : p.read p.location = some p.payload := by
  rw [read,dif_pos rfl]

theorem read_none (p : saved) (a : address) : p.read a = none ↔ p.location ≠ a := by
  unfold read
  split <;> simp [*]

end Packet

variable (v : Choice P V k) (w : Key n m M)
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)

def packetKey : address := ⟨v,w.2,w.1,z⟩

def savePacket (draw : (joint v w raw z).All) (records : ∀ j, (joint v w raw z).Record j)
    (extra : W) : saved :=
  ⟨v,w.2,⟨w.1,z⟩,draw,records,extra⟩

variable (probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W)

def saveProbe (v : Choice P V k) (w : Key n m M) (z : (watchAt v w).Transcript) :
    experiment v w raw z (saved) where
  A := (probe v w z).A
  raw := (probe v w z).raw
  extract := (probe v w z).extract
  save y r a := savePacket P V hε hε' μ hμ weighted hn α raw v w z y r ((probe v w z).save y r a)

local notation "loc" => packetKey P V hε hε' μ hμ weighted hn α raw v w z
local notation "makePacket" => savePacket P V hε hε' μ hμ weighted hn α raw v w z
local notation "pairedDraw" => joint v w raw z
local notation "lifted" => saveProbe P V hε hε' μ hμ weighted hn α raw probe v w z

theorem savePacket_location (y : (pairedDraw).All) (r : ∀ j, (pairedDraw).Record j) (a : W) :
    (makePacket y r a).location = loc := rfl

theorem savePacket_read (y : (pairedDraw).All) (r : ∀ j, (pairedDraw).Record j) (a : W) :
    (makePacket y r a).read loc = some (y,r,a) :=
  Packet.read_self _

private def fallbackSelector (q t l : ℕ) : Lengths.Chosen q t l ↪ Place q t l :=
  (Lengths.into q t l false).trans ⟨Sigma.mk false,sigma_mk_injective⟩

/-- A total selector for a specified role and key. The fallback is an
injection into the left child and is used only off the requested key. -/
def readSelector (j : Reserved (distances P V m v) (level P V v)) (a : saved) :
    (pairedDraw).Pick j :=
  match a.read loc with
  | none => fallbackSelector (q (distances P V m v) (level P V v) j.val)
      j.val.1.val j.val.2.2.val
  | some q => (q.1 j).sel

theorem readSelector_save (j : Reserved (distances P V m v) (level P V v))
    (y : (pairedDraw).All) (r : ∀ i, (pairedDraw).Record i) (a : W) :
    readSelector P V hε hε' μ hμ weighted hn α raw v w z j (makePacket y r a) = (y j).sel := by
  rw [readSelector,savePacket_read]

theorem saveProbe_location (y : (pairedDraw).All) (r : ∀ j, (pairedDraw).Record j)
    (a : (probe v w z).A) : ((lifted).save y r a).location = loc := rfl

theorem saveProbe_read (y : (pairedDraw).All) (r : ∀ j, (pairedDraw).Record j)
    (a : (probe v w z).A) :
    ((lifted).save y r a).read loc = some (y,r,(probe v w z).save y r a) :=
  Packet.read_self _

theorem saveProbe_selector (j : Reserved (distances P V m v) (level P V v))
    (y : (pairedDraw).All) (r : ∀ i, (pairedDraw).Record i) (a : (probe v w z).A) :
    readSelector P V hε hε' μ hμ weighted hn α raw v w z j ((lifted).save y r a) = (y j).sel :=
  readSelector_save P V hε hε' μ hμ weighted hn α raw v w z j y r _

end
end IntervalSums.TurnRead.Physical
