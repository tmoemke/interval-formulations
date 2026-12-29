/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretProjection
public import IntervalSums.GramProgram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Letter marginals of the grammar LP

If the columns can read each ordinary tuple count, a feasible signed
combination of derivations induces an ordinary nonnegative flow. Sampling
this flow recovers the letter marginals without using a score estimate.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Signed Signed.Gram Upper.NamedKey

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

noncomputable section

variable {n k K : ℕ} {S A I Z C : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)
local notation "G₀" => base P V k

variable [Fintype (Legal (base P V k))] [DecidableEq (Choice P V k)] (X : C → Test (Choice P V k))

def Counts : Prop :=
  ∀ t, Observable (measurements P V X) (fun ω => ω.val.count t)

private def same {U T : Type} (G : System U T) : Projection G G :=
  ⟨id,id,fun _ => rfl,fun t => by change G.kids t = _; cases G.kids t <;> rfl,fun _ h => h⟩

variable [Fintype (Choice P V k)] [Fintype (Grammar.Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Grammar.Nodes n V.H (Scale.digits ε) k S)] [DecidableEq A]

theorem counts_round (hc : Counts P V X) (s : Ω → ℝ)
    (ht : ∑ ω, s ω = 1) (hp : Positive s (measurements P V X)) :
    ∃ u : Z → ℝ, (table s (emissionsAt P V),u) ∈ jointHull P := by
  let L (ω : Ω) := Law.pure ω.val
  have hs : Sample (measurements P V X) L G₀ := by
    refine ⟨fun ω => ?_,fun ω _ _ => ω.property,fun t => ?_⟩
    · simp [Law.Normal,L]
    simpa only [L,Law.pure_avg] using hc t
  let F := signed_feasible_of_separate s L (TurnRead.separated _) ht hs.normal hs.support (hs.nonneg hp)
  have d : Projective s (same G₀) F.law := by
    refine ⟨F.normal,F.supports,fun f => ?_⟩
    rw [F.avg_total,signed_total]
    simp only [L,Law.pure_avg]
    rfl
  have hh : Nonempty Ω := by
    by_contra! h
    simp at ht
  let x₀ := (Decorated.decode hh.some.property).choose
  let q := same G₀
  let K := F.law.map (Program.word q x₀)
  have hK : K.Supports P.Accepted := by
    intro j hj
    change P.Accepted (Program.word q x₀ (F.law.draw j))
    rw [Program.word,dif_pos (d.support j hj)]
    exact (Program.has_word q _ (d.support j hj)).choose.property
  have h := hull_of_law P K (by simpa [K,Law.Normal] using d.normal) hK
  exact ⟨_,(congrArg (fun e => (e,fun z => K.avg fun x => P.value x z))
    (funext (d.letter_avg x₀))) ▸ h⟩

variable (Y : Z → Test (Choice P V k))

theorem marginals (hk : K ≤ k) (hc : Counts P V X)
    (e : Fin n × A → ℝ) (v : Z → ℝ)
    (he : (e,v) ∈ Gram.region (Grammar.entries (K := K) id X Grammar.project)
      (Grammar.values Y Grammar.project)) :
    ∃ u : Z → ℝ, (e,u) ∈ jointHull P := by
  obtain ⟨s,ht,hp,hy⟩ := he
  have h := (Grammar.positive id X Grammar.project (TurnRead.carries k) hk
    (fun ω => ω.property) s ht).mp hp
  have heq : table s (emissionsAt P V) = e := funext fun j => congrFun hy (.inl j)
  rw [← heq]
  exact counts_round P V X hc s ht h.1

end
end IntervalSums.TurnRead.Physical.Build
