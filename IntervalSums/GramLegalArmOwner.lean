/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Following a fixed cut through its owners

Each occupied tuple on a path carries a suffix of the block index.
Its final bit is therefore the bit of any cut that the tuple owns.
The parent owns all of the child's cuts, including the one used to
select the path.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.PatternRoles Layout Enlarged Decorated RankData

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {n k m M : ℕ} {S A I Z D Y : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [DecidableEq (Choice P V k)] {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {mode : EndpointMode} {hn : 0 < n}

namespace Tally

variable {ω : Legal (TurnRead.base P V k)} {v p : Choice P V k} {h : ℕ} {c : Fin (n+1)}
local notation "R" => legalRanks P V ω

theorem owns.bit (hv : owns (P := P) (V := V) v h c) (hk : 0 < k) (ht : 0 < ω.val.count v) :
    childBit P V v = (R).index h c % 2 := by
  have lab : labelled P V v ω := ⟨ht,hv.1⟩
  have hc := (owns_iff (ω := ω) R lab (fun _ => rfl) hv.2.1 c).mp hv
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp hv.1
  have he := occupied_memory ω.property ht hb
  rw [childBit,hb,Option.getD_some,he,hc,← hv.2.1]
  exact Turns.suffix (K := k) (k := 1) hk _

theorem owns.ascend (hv : owns (P := P) (V := V) v h c) (ht : 0 < ω.val.count v) (hp : 0 < ω.val.count p)
    (ha : owns (P := P) (V := V) p (level P V v + 1) (src v).1.lo) : owns (P := P) (V := V) p (h+1) c := by
  rw [hv.2.1] at ha
  have hi := owns_iff (ω := ω) R (v := p) ⟨hp,ha.1⟩ (fun _ => rfl) ha.2.1
  have hc := (owns_iff (ω := ω) R (v := v) ⟨ht,hv.1⟩ (fun _ => rfl) hv.2.1 c).mp hv
  rw [hi,← (hi _).mp ha,(R).index_add,(R).index_add,hc]

theorem distance_record (hv : labelled P V v ω) (hk : Full.cap m ≤ k)
    (hh : level P V v = h) (d : Fin (Full.cap m)) (a : Bool)
    (hd : sourceDistance P V m v (level P V v) (some a) = d) (hp : 0 < d.val) :
    Shift.Records V.H h (Full.cap m) ((R).index h (src v).1.lo * 2^h) (!a) d.val := by
  have hw := distance R v hv (fun _ => rfl) hk (some a)
  rw [hd,hh] at hw
  rw [hw] at hp ⊢
  exact lookup_positive_record hp

end Tally

namespace PacketExperiment

variable [Fintype (Legal (TurnRead.base P V k))] [Fintype (Choice P V k)]
    [Fintype S] [Fintype D] [Fintype Y]
    (e : PacketExperiment (k := k) P V μ hμ mode hn m M D Y)

attribute [local instance] PacketPlan.states PacketPlan.labels PacketPlan.eqU PacketPlan.eqT

local notation "plan" => e.withKeys.plan
local notation "v₀" => (plan).proj.tuple

theorem saved_local {x : Flow.Tree (plan).T} (hw : Witnessed (plan).draws x)
    {t : (plan).T} (ht : 0 < x.count t) (hl : (src (v₀ t)).2 ≠ none) :
    Tally.LocalKey μ hμ mode hn (v₀ t) (e.savedKey t) := by
  obtain ⟨ω,h⟩ := hw t ht
  exact e.savedKey_witness t ω h hl

end PacketExperiment
end
end IntervalSums.TurnRead.Physical.Build.Closed
