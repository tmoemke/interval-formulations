/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportPipeline
public import IntervalSums.ReportRateRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 17 and Corollary 18 on four tapes
The exponent and finite control are uniform over an entire family
equipped with one polynomial-time evaluation routine. Bounds hold
throughout each computation, including when there is no feasible path.
-/
namespace IntervalSums.ReportRaw
open MixedService Machine Adaptive.Cap Signed.Gram.Parameters
open Machine.Multitape Machine.SumProgram
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

def Runs (p : Prog) (input output : Tape) (T : ℝ) : Prop :=
  let tm := compile p.machine
  let src := setup (p.start, streams input [])
  ∃ j : ℕ, (j : ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams output [])) ∧
    ∀ a ≤ j, ∀ b, tm.run a src = some b →
      (space b.2:ℝ) ≤ input.length + 4*T + 4

theorem compile_rate {ι : Type} {x y : ι → Tape} {R : ι → ℕ} (T : ι → ℕ → ℝ)
    (h : PT R x y) (b : ∀ i k, (((R i + 2)^k : ℕ):ℝ) ≤ T i k) :
    ∃ (p : Prog) (k : ℕ), ∀ i, Runs p (x i) (y i) (T i k) := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨j,hj,q,e,g⟩ := hp i
  refine ⟨j,(Nat.cast_le.mpr hj).trans (b i k),q,e,fun a ha u hu => ?_⟩
  apply (Nat.cast_le (α := ℝ) |>.mpr (g a ha u hu)).trans
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (b i k) (by norm_num)) _) _

namespace Raw
variable {V G I : Type} {n : ℕ} [Fintype I] (p : Raw V G I n)
  {c : ℕ} (hc : 0 < c)
/-- Both the capacity table and the request list are already on the input
tape. The final time bounds use the length of that tape itself. -/
theorem source_length (c : ℕ) :
    n + Fintype.card I + 2 ≤ (p.sourceTape c).length := by
  have t {A : Type} (e : A → Tape) (l : List A) : l.length ≤ (table e l).length := by
    simpa only [List.length_map] using! rows_length (l.map e)
  have f : n+1 ≤ p.capacities.length := by
    unfold capacities
    apply le_trans _ (t _ _)
    simp only [List.length_finRange, le_refl]
  have g : Fintype.card I ≤ (table p.asks (MixedPivot.ordered I)).length := by
    simpa only [MixedPivot.ordered,Finset.length_toList,Finset.card_univ] using
      t p.asks (MixedPivot.ordered I)
  simp only [sourceTape,input,Frame.length_encode]; omega

theorem lp_length (c : ℕ) (r : Power) :
    n + Fintype.card I + 2 ≤ (p.lpInput c r).length := by
  have := p.source_length c
  rw [lpInput,Frame.length_encode]; omega

def lpTime (r : Power) (k : ℕ) :=
  let L := (p.lpInput c r).length
  bound L (p.config c hc) p.Q (CutSize.factor L 1 r.real p.Q) k

def scalarTime (k : ℕ) :=
  let L := (p.sourceTape c).length
  bound L (p.config c hc) p.Q (2*Lower.logTwo (2*p.Q)) k

theorem lp_bound (r : Power) (k : ℕ) :
    ((((p.resource (p.lpInput c r) hc (p.selectedQ r.real))+2)^k : ℕ) : ℝ) ≤
      p.lpTime hc r k :=
  have h := p.lp_length c r
  p.rate r.real (p.config c hc) (by omega) (by omega) (by omega) k

theorem scalar_bound (k : ℕ) :
    ((((p.resource (p.sourceTape c) hc 1)+2)^k : ℕ) : ℝ) ≤ p.scalarTime hc k :=
  have h := p.source_length c
  p.rate_one (p.config c hc) (by omega) (by omega) (by omega) k

end Raw

variable {ι : Type} {n c : ι → ℕ} {V G I : ι → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}
    (hc : ∀ i, 0 < c i)
    (ev : Evaluator p)

include ev

/-- The expected reward and the original coordinates refer to one LP. -/
theorem lp_tapes [∀ i, Fintype (G i)] [∀ i, Fintype (V i)] (r : ι → Power) :
    ∃ (m : Prog) (k : ℕ), ∀ i,
      (p i).Sandwich (r i).real (hc i) ∧
      (∀ η, (p i).Slack (c i) η →
        let Y := (p i).problem (c i)
        retain η '' Y.hull Y.outer ⊆ Y.hull Y.inner) ∧
      (∀ N : ℕ, 2 ≤ N → n i ≤ N → Fintype.card (I i) ≤ N →
        Fintype.card (G i) ≤ N → Fintype.card (V i) ≤ N →
        ((p i).rowCount (hc i) (r i).real : ℝ) ≤
          bound N ((p i).config (c i) (hc i)) (p i).Q
            (CutSize.factor N 1 (r i).real (p i).Q) 43) ∧
      Runs m ((p i).lpInput (c i) (r i)) ((p i).printed (r i).real (hc i))
        ((p i).lpTime (hc i) (r i) k) := by
  obtain ⟨m,k,h⟩ := compile_rate (fun i => (p i).lpTime (hc i) (r i))
    (lpController hc ev r) (fun i => (p i).lp_bound (hc i) (r i))
  exact ⟨m,k,fun i => ⟨(p i).formulation (hc i) (r i).real,
    fun η s => ((p i).original (hc i) (r i).real η s).1,
    fun _ => (p i).rows (hc i) (r i).real,h i⟩⟩

/-- One-sided loss bounds for the printed additive grammar, with at most
two pivot rules per position and one scan rule per request. -/
theorem objective_tapes :
    ∃ (m : Prog) (k : ℕ), ∀ i,
      (p i).Penalties (hc i) ∧
      Runs m ((p i).sourceTape (c i)) ((p i).task (hc i)).input
        ((p i).scalarTime (hc i) k) := by
  obtain ⟨m,k,h⟩ := compile_rate (fun i => (p i).scalarTime (hc i))
    (scalarController hc ev).1 (fun i => (p i).scalar_bound (hc i))
  exact ⟨m,k,fun i => ⟨(p i).penalties (hc i),h i⟩⟩

/-- The same optimizer serves every admissible slack fraction. It needs
neither the fraction nor a thinning distribution on its input tape. -/
theorem service_tapes :
    ∃ (m : Prog) (k : ℕ), ∀ i,
      (∀ η, (p i).Slack (c i) η → ((p i).task (hc i)).guarantee η) ∧
      Runs m ((p i).sourceTape (c i)) ((p i).task (hc i)).output
        ((p i).scalarTime (hc i) k) := by
  obtain ⟨m,k,h⟩ := compile_rate (fun i => (p i).scalarTime (hc i))
    (scalarController hc ev).2 (fun i => (p i).scalar_bound (hc i))
  exact ⟨m,k,fun i => ⟨(p i).solution (hc i),h i⟩⟩

end
end IntervalSums.ReportRaw
