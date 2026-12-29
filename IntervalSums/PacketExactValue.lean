/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exact address scores and the word decoded from a packet derivation

At a target, use the common resolution of the selected pattern to
read both anchor ranks. No proxy marks enter this evaluation.
The checked ranks and the program's word decoder refer to the same
word, as witnessed by the emitted letter indicators.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} [Fintype Z] {weight : Z → ℝ} {α : I → ℝ}
    {hk : m + Full.cap m ≤ k}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

local notation "saved" => Packet P V hε hε' μ hμ weighted hn α raw W
local notation "fullTuple" => PacketTuple P V hε hε' μ hμ weighted hn α raw W

variable {probe : ∀ v w z, probeAt P V hε hε' μ hμ weighted hn α v w raw z W}
    {T : Flow.Tree (PacketTuple P V hε hε' μ hμ weighted hn α raw W)}

namespace Packet

variable (a : Packet P V hε hε' μ hμ weighted hn α raw W)
    (R : RankData n V.H) (p : Pattern) (z : Z)

/-- Anchor direction agrees with the orientation of `Target.argument`. -/
def exactLabel (b : Bool) (z : Z) :=
  let i := P.query (P.addr z).index
  Target.bucket (2^a.bandCount p) (level P V a.tuple)
    (R.r (if b then i.b else i.a))

def exactPayoff (z : Z) :=
  if hp : a.selection z ≠ fun _ => none then
    let p : Pattern := ⟨a.selection z,hp⟩
    Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z)
      (a.exactLabel R p false z) (a.exactLabel R p true z)
  else (P.addr z).score.eval 1 1

omit [Fintype Z] in
theorem exactPayoff_eq (hp : a.selection z = p.val) :
    a.exactPayoff R z =
      Target.payoff P (Scale.levels P V) p (2^a.bandCount p) z (a.targetLabel R p z)
        (a.exactLabel R p false z) (a.exactLabel R p true z) := by
  have hn : a.selection z ≠ fun _ => none := hp.symm ▸ p.property
  rw [exactPayoff,dif_pos hn,show (⟨a.selection z,hn⟩ : Pattern) = p from Subtype.ext hp]

omit [Fintype Z] in
theorem exactPayoff_none (hp : a.selection z = fun _ => none) :
    a.exactPayoff R z = (P.addr z).score.eval 1 1 :=
  dif_neg (not_not.mpr hp)

end Packet

omit [Fintype I] [Fintype Z] in
private theorem word_inj {x y : Word n A} (h : ∀ i, letters x i = letters y i) : x = y := by
  funext i
  have he := h (i,x i)
  by_contra hn
  simp [letters,Ne.symm hn] at he

namespace VerifierTree
variable (H : VerifierTree weight hk probe T)

include H

def decodedWord := (Decorated.decode H.projected).choose

theorem decoded_accepted : P.Accepted H.decodedWord :=
  (Decorated.decode H.projected).choose_spec.1

theorem checked_error (z : Z) :
    |P.value H.decodedWord z - H.ranks.checked P (Scale.levels P V) z| ≤ 3 * ε / 8 :=
  Scale.checked_error P V H.decodedWord hε hε'
    (Decorated.decode H.projected).choose_spec.2.1 z

local notation "envAt" => CatalogueData.Note m M (Samples P V) × Sheet m Z
local notation "projection" => Ports.erase (TurnRead.base P V k) (envAt) (saved)

theorem letter_eq (i : Fin n × A) :
    T.total (Program.emitLetter projection i) = letters H.decodedWord i := by
  have he (f) := (Decorated.decode H.projected).choose_spec.2.2.2 f
  simp only [Decorated.total_output,add_left_inj] at he
  exact (T.map_total Prod.fst _).symm.trans (Decorated.indicators he i)

theorem decodedWord_eq (x₀ : Word n A) :
    H.decodedWord = Program.word projection x₀ T := by
  rw [Program.word,dif_pos H.accepted]
  exact word_inj (fun i => (H.letter_eq i).symm.trans
    ((Program.has_word projection T H.accepted).choose_spec i))

theorem checked_weighted (w : Z → ℝ) :
    |(∑ z, w z * P.value H.decodedWord z) -
     (∑ z, w z * H.ranks.checked P (Scale.levels P V) z)| ≤
      3 * ε / 8 * IntervalSums.mass w := by
  rw [← sum_sub_distrib,IntervalSums.mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← mul_sub,abs_mul,mul_comm (3 * ε / 8)]
  exact mul_le_mul_of_nonneg_left (H.checked_error z) (abs_nonneg _)

theorem exact_targets (w : Z → ℝ) :
    T.total (fun t => ∑ z, if t.2.2.2.2.targets z then
      w z * t.2.2.2.2.exactPayoff H.ranks z else 0) =
      ∑ z, w z * (H.targetPacket z).exactPayoff H.ranks z :=
  H.sum_targets fun a z => w z * a.exactPayoff H.ranks z

theorem proxy_targets (w : Z → ℝ) :
    T.total (fun t => ∑ z, if t.2.2.2.2.targets z then
      w z * (t.2.2.2.2.proxyPayoff H.ranks z - (P.addr z).score.eval 1 1) else 0) =
      (∑ z, w z * (H.targetPacket z).proxyPayoff H.ranks z) -
      (∑ z, w z * (P.addr z).score.eval 1 1) := by
  rw [H.sum_targets (fun a z => w z * (a.proxyPayoff H.ranks z - (P.addr z).score.eval 1 1)),
    ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => mul_sub _ _ _

end VerifierTree

end
end IntervalSums.TurnRead.Physical
