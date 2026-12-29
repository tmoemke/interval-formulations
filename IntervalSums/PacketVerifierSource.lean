/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierTruth
public import IntervalSums.PacketVerifierReplay

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The source forecast on the sampled rank block

At any depth-zero verification slot, the forecast is the actual decoded
vector of a subdivision of the sampled rank block. The comparison policy,
physical header and seed are those already present at the selected slot.
-/
namespace IntervalSums.Anchor.Subdivision
open Classical Finset
noncomputable section

variable {z : ℕ → ℝ} {a D d f n j : ℕ} {g : ℝ} {c : Cell} {l r : Shape}
    {s : Finset ℕ} {b b' : ℕ → Cell}

theorem Builds.unique (h : Builds z D a d g j f s c l b)
    (h' : Builds z D a d g j f s c r b') : l = r ∧ b = b' := by
  induction h generalizing r b' with
  | leaf ht =>
    cases h' with
    | leaf => exact ⟨rfl,rfl⟩
    | fork hh => exact (ht hh).elim
  | fork ht _ _ hl hr =>
    cases h' with
    | leaf hh => exact (hh ht).elim
    | fork _ h₁ h₂ =>
      obtain ⟨rfl,rfl⟩ := hl h₁
      obtain ⟨rfl,rfl⟩ := hr h₂
      exact ⟨rfl,rfl⟩

theorem Witness.unique (W V : Witness z D a d f n g c) : W = V := by
  cases W
  cases V
  rename_i x y _ _ hx hy _ _ _ a b _ _ ha hb _ _ _
  obtain ⟨rfl,rfl⟩ := hx.unique ha
  obtain ⟨rfl,rfl⟩ := hy.unique hb
  rfl

end
end IntervalSums.Anchor.Subdivision

namespace IntervalSums.Upper.NamedKey.GridFit.Origin
open Classical Finset Anchor.Subdivision Anchor.Subdivision.Witness Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

variable {m P : ℕ} {Ω : Type} {k : Fin (Full.cap m)} (A : Origin P Ω k)

/-- The physical witness type depends on the header, not on the
word, seed, or comparison policy. -/
abbrev On (w : ℕ → ℝ) :=
  Witness w (D P k.val) (m-k.val/2) A.H.d A.H.f (perfect (m-k.val/2)).size
    (2^A.H.f) A.H.c

theorem replay_vector (p : Policy) (x : Ω) (s : Scope k) (hs : s.K = univ)
    {w : ℕ → ℝ} (hw : Monotone w)
    (hc : ∀ i, A.checked s (A.scan p s x) i (w ((perfect (m-k.val/2)).orderAt 0 i))) :
    ∃ V : A.On w, V.full hw = (A.W x).full (A.hz x) ∧
      V.reply hw p.α p.u A.seed = (A.W x).reply (A.hz x) p.α p.u A.seed ∧
      A.vector p x = V.decoded hw p.α p.u A.seed (V.reply hw p.α p.u A.seed) := by
  obtain ⟨V,h₁,h₂,h₃⟩ := (A.W x).replay_checked (A.hz x) hw p.α p.u A.seed
    (perfect_scale _ s.pos) s.room hs hc
  unfold On
  rw [← (A.W x).scale]
  exact ⟨V,h₁,h₂,h₃.symm⟩

end
end IntervalSums.Upper.NamedKey.GridFit.Origin

namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData Comparison Comparison.Pivot
  Anchor.Subdivision.Witness Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "G₀" => TurnRead.base P V k
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W


attribute [local instance] Policy.fin

namespace Packet
variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)
    (b : Fin 16) (d : Fin (Full.cap m)) (he : p.descent p.height b d)

abbrev sourceIndex := p.routeIndex p.height b d he
abbrev sourceData := p.monitor.data (p.sourceIndex b d he)
abbrev sourcePolicy := p.monitor.policy (p.sourceIndex b d he)

def sourceForecast := p.monitor.forecastAt (p.downSlot p.height b d) d p.transcript

theorem source_full :
    (p.monitor.scope (p.sourceIndex b d he)).K = Finset.univ := by
  change verificationSet id (p.height + min (p.height-p.height) m) (m-d.val/2)
    p.height ((src p.tuple).2.getD (Turns.memory k 0)) = _
  rw [Nat.sub_self,min_eq_left (Nat.zero_le _),Nat.add_zero,verification_start]

end Packet

variable [Fintype Z] {weight : Z → ℝ} {hk : m + Full.cap m ≤ k}
    {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}

namespace VerifierTree
variable
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}
    (H : VerifierTree weight hk probe T)

variable (t : PacketTuple P V hε hε' μ hμ weighted hn α raw W)
    (ht : 0 < T.count t) {b : Fin 16} {d : Fin (Full.cap m)}
    (hen : t.2.2.2.2.descent t.2.2.2.2.height b d)

local notation "topP" => Prod.snd (Prod.snd (Prod.snd (Prod.snd t)))
local notation "levelAt" => Packet.height topP
local notation "depth" => m-d.val/2


def sourceCoords (d : Fin (Full.cap m)) :=
  Anchor.Subdivision.coords (H.block t) (m-d.val/2) ((heights P V μ hμ weighted).T levelAt)

theorem coords_mono (d : Fin (Full.cap m)) : Monotone (H.sourceCoords t d) :=
  Anchor.Subdivision.coords_mono _ _ ((heights P V μ hμ weighted).separated levelAt)

include ht hen

set_option maxHeartbeats 600000 in
theorem source_forecast :
    let A₀ := (topP).sourceData b d hen
    let p := (topP).sourcePolicy b d hen
    let s := (topP).seed d
    ∃ F : A₀.On (H.sourceCoords t d),
      (topP).sourceForecast b d =
        F.decoded (H.coords_mono t d) p.α p.u s (F.reply (H.coords_mono t d) p.α p.u s) := by
  intro A₀ p s
  obtain ⟨x,hw⟩ := H.witness t ht
  let j := (topP).sourceIndex b d hen
  have hf := (topP).source_full b d hen
  have h (i) := H.confirmed t ht hen i
  unfold Packet.confirmed at h
  rw [hw.actual_monitor.2] at h
  obtain ⟨F,_,_,hv⟩ := A₀.replay_vector p x ((topP).monitor.scope j) hf (H.coords_mono t d) h
  refine ⟨F,?_⟩
  have hs : A₀.seed = s := (topP).down_seed levelAt b d hen
  rw [← hs,← hv,Packet.sourceForecast,hw.actual_monitor.2]
  exact (topP).monitor.forecastAt_actual _ d A₀ p x j rfl rfl hf (HEq.refl _) rfl

theorem source_forecast_eq (F : ((topP).sourceData b d hen).On (H.sourceCoords t d)) :
    let p := (topP).sourcePolicy b d hen
    let s := (topP).seed d
    (topP).sourceForecast b d =
      F.decoded (H.coords_mono t d) p.α p.u s (F.reply (H.coords_mono t d) p.α p.u s) := by
  obtain ⟨F',he⟩ := H.source_forecast t ht hen
  rw [Anchor.Subdivision.Witness.unique F F']
  exact he

end VerifierTree
end
end IntervalSums.TurnRead.Physical
