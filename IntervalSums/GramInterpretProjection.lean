/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInterpretData
public import IntervalSums.CataloguePlan
public import IntervalSums.TurnReadSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Letter and shift constraints under an enlarged tree law

Matching the totals of the projected tuples suffices to transport
the letter marginals and all the shift inequalities. The law may
depend on the objective, and the original coefficients can be signed.
-/
namespace IntervalSums.TurnRead.Physical.Build
open Classical Finset Flow Flow.System Flow.TreeGram.Automaton Signed Signed.Gram Upper.NamedKey

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

noncomputable section

variable {n k m : ℕ} {S A I Z C U T : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}

local notation "Tuple" => Choice P V k
local notation "Ω" => Legal (base P V k)

variable [Fintype (Legal (base P V k))] {B : C → Test (Choice P V k)} {s : Legal (base P V k) → ℝ}
    {G : System U T} {q : Projection G (base P V k)} {K : Law (Flow.Tree T)}

structure Projective (s : Ω → ℝ) (q : Projection G (base P V k)) (K : Law (Flow.Tree T)) : Prop where
  normal : K.Normal
  support : K.Supports G.Accepted
  total : ∀ f : Tuple → ℝ,
    K.avg (Flow.Tree.total (f ∘ q.tuple)) = eval s (fun ω => ω.val.total f)

theorem Admissible.word (hs : Admissible P V m B s) : Nonempty (AcceptedWord P) := by
  have hn : Nonempty (Legal (base P V k)) := by
    by_contra! h
    have e := hs.1
    simp at e
  obtain ⟨ω⟩ := hn
  exact ⟨⟨_,(Decorated.decode ω.property).choose_spec.1⟩⟩

namespace Projective

variable (d : Projective s q K)
include d

theorem shifts (hs : Admissible P V m B s) (hk : Full.cap m ≤ k)
    (t : Fin (n+1)) (h : ℕ) (hh : h ≤ V.H+1) :
    ShiftInequalities K.weight (fun i => rank ((K.draw i).map q.tuple) t) V.H h (Full.cap m) := by
  have e (g : Fin (2^Full.cap m) → ℝ) :
      K.avg (fun x => g (Turns.memory (Full.cap m) (rank (x.map q.tuple) t / 2^h))) =
        eval s (fun ω => g (Turns.memory (Full.cap m) (rank ω.val t / 2^h))) := by
    let f : Tuple → ℝ := Decorated.observe (localRead id h t.val g)
    rw [K.avg_congr (g := Flow.Tree.total (f ∘ q.tuple))
      (fun j hj => (projected_read t q (carries k) hk hh (d.support j hj) g).symm),d.total f]
    exact congrArg (eval s) (funext fun ω => TurnRead.read id t g (carries k) hk hh ω.property)
  intro b i hi
  have eq := e (fun u => if Shift.Records V.H h (Full.cap m) (u.val * 2^h) b (i+1) then 1 else 0)
  simp only [← Turns.records (Nat.succ_le_of_lt hi),Law.avg,eval,mul_ite,mul_one,mul_zero] at eq
  exact eq.trans_le (hs.2.2 t h hh b i hi)

variable [DecidableEq A] (x₀ : Word n A)

theorem letter_avg (i : Fin n × A) :
    K.avg (fun x => letters (Program.word q x₀ x) i) = table s (emissionsAt P V) i := by
  let f : Tuple → ℝ := fun t => Ordinary.indicator i (Decorated.base t)
  have he (j) (hj : 0 < K.weight j) :
      letters (Program.word q x₀ (K.draw j)) i = (K.draw j).total (f ∘ q.tuple) := by
    rw [Program.word,dif_pos (d.support j hj)]
    exact ((Program.has_word q _ (d.support j hj)).choose_spec i).symm
  rw [K.avg_congr (g := Flow.Tree.total (f ∘ q.tuple)) he,d.total f]
  apply congrArg (eval s)
  funext ω
  dsimp only [f]
  rw [emissionsAt,letter,emissions_value,Decorated.total_indicator]
  congr 1
  unfold Ordinary.indicator
  apply congrArg Ordinary.emit
  funext l a
  by_cases h : l = i.1 ∧ a = i.2 <;> simp [h]

theorem decoding [Fintype Z] (w : Z → ℝ) (f : Ω → ℝ) (b : ℝ)
    (h : eval s f ≤ K.avg (fun x => ∑ z, w z * P.value (Program.word q x₀ x) z) + b) :
    Decoding P s (emissionsAt P V) w f b := by
  refine ⟨K.map (Program.word q x₀),by simpa [Law.Normal] using d.normal,?_,d.letter_avg x₀,h⟩
  intro j hj
  change P.Accepted (Program.word q x₀ (K.draw j))
  rw [Program.word,dif_pos (d.support j hj)]
  exact (Program.has_word q _ (d.support j hj)).choose.property

end Projective

end
end IntervalSums.TurnRead.Physical.Build
