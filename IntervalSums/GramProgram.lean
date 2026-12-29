/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramCompile
public import IntervalSums.GramWeights
public import IntervalSums.GramMatrix
public import IntervalSums.TreeGramSubtrees

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The dense coefficient table on the decorated turn grammar

The finite enumeration of legal trees is used only to state the
rounding assumption. All computational inputs use the finite state
and tuple alphabets or individual test automata.
-/

namespace IntervalSums.Signed.Gram.Grammar

open Finset Mixed Flow Flow.TreeGram Flow.TreeGram.Automaton

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096

abbrev Nodes (n H D k : ℕ) (S : Type) := Decorated.State n H D S (Fin (2^k))

def program {n H D k : ℕ} {S A I Z C : Type} [DecidableEq A]
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (M : C → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (Y : Z → Test (Decorated.Tuple P X δ H D (TurnRead.rules k)))
    (K : ℕ) [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (Decorated.Tuple P X δ H D (TurnRead.rules k))]
    [Fintype (Nodes n H D k S)] [DecidableEq (Nodes n H D k S)]
    [DecidablePred (Decorated.grammar P X δ H D (TurnRead.rules k)).root] :=
  outputTable (Decorated.grammar P X δ H D (TurnRead.rules k))
    (fun i => (tests (K := K) id M Y i).read)

variable {n k : ℕ} {S A I Z C : Type} [Fintype I] [DecidableEq A]
    {P : Instance n A S I Z} {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    (M : C → Test (TurnRead.Choice P V k)) (Y : Z → Test (TurnRead.Choice P V k))
    (K : ℕ) [Fintype A] [Fintype Z] [Fintype C] [DecidableEq C] [DecidableEq Z]
    [Fintype (TurnRead.Choice P V k)]
    [Fintype (Nodes n V.H (Scale.digits ε) k S)]
    [DecidableEq (Nodes n V.H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P V k).root]

local notation "G" => TurnRead.base P V k
local notation "D₀" => fun i => Test.read (tests (K := K) id M Y i)
local notation "F" => Output (Columns C n V.H K) (axes n A Z)
local notation "N" => Nodes n V.H (Scale.digits ε) k S

theorem program_ops {r : ℕ} (hr : 2 ≤ r)
    (hm : ∀ c, Fintype.card (M c).State ≤ r)
    (hy : ∀ z, Fintype.card (Y z).State ≤ r) :
    (program M Y K).ops ≤
      (Fintype.card (Index C A Z n V.H K))^2 *
        (TreeGram.cost (Fintype.card N) (Fintype.card N) (Fintype.card (TurnRead.Choice P V k)) (r^2)+1)
        + (Fintype.card F)^2 * (2 * (Fintype.card (Index C A Z n V.H K))^2+3) :=
  output_ops G D₀ (states id M Y hr hm hy)

theorem program_fits {d b r : ℕ} (hd : 0 < d) (hb : d ≤ b)
    (hK : 2^K ∣ d) (h₂ : 2 ≤ b) (hr : b ≤ 2^r)
    (hN : Fintype.card N ≤ b) (hT : Fintype.card (TurnRead.Choice P V k) ≤ b)
    (hm : ∀ c, Fintype.card (M c).State ≤ b)
    (hy : ∀ z, Fintype.card (Y z).State ≤ b)
    (hm' : ∀ c, Weights (M c).read d b)
    (hy' : ∀ z, Weights (Y z).read d b) (i j : F) :
    Fits (8 * r * ((n+1)*(V.H+2)+1)) (((program M Y K).read (i,j)).val) :=
  output_fits G D₀ (fun a =>
    ⟨hd,hb,hN,hT,states id M Y h₂ hm hy a,weights id M Y hd hb hK hm' hy' a⟩)
    (Capacity.ofNodes G (by positivity) (fun _ _ h => decorated_nodes h)) hr i j

omit [Fintype C] [DecidableEq C] [DecidableEq Z] [Fintype Z] [Fintype A] in
theorem program_intermediate {d b r : ℕ} (hd : 0 < d) (hb : d ≤ b)
    (hK : 2^K ∣ d) (h₂ : 2 ≤ b) (hr : b ≤ 2^r)
    (hN : Fintype.card N ≤ b) (hT : Fintype.card (TurnRead.Choice P V k) ≤ b)
    (hm : ∀ c, Fintype.card (M c).State ≤ b)
    (hy : ∀ z, Fintype.card (Y z).State ≤ b)
    (hm' : ∀ c, Weights (M c).read d b)
    (hy' : ∀ z, Weights (Y z).read d b) (i j : Index C A Z n V.H K)
    (a : ℕ) {x : ℚ} (hx : Intermediate G ((tests id M Y i).read.tensor
      (tests id M Y j).read) a x) :
    Fits (8 * r * ((n+1)*(V.H+2)+1)) x := by
  have data (l : Index C A Z n V.H K) : Data G (tests id M Y l).read d b :=
    ⟨hd,hb,hN,hT,states id M Y h₂ hm hy l,weights id M Y hd hb hK hm' hy' l⟩
  exact entry_intermediate_fits (data i) (data j)
    (Capacity.ofNodes G (by positivity) (fun _ _ h => decorated_nodes h)) hr a hx

variable [Fintype (Legal (TurnRead.base P V k))]

theorem program_correct (e : Fin n × A → ℝ) (v : Z → ℝ) :
    (e,v) ∈ region (entries (K := K) id M project) (values Y project) ↔
      ∃ w : Aux (Columns C n V.H K) (axes n A Z) → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w (Sum.elim e v) j *
          (((program M Y K).read (i,j)).val : ℝ) = 0 :=
  output_correct G D₀ _ _ (correct id M Y project) (Sum.elim e v)

def feasible (e : Fin n × A → ℝ) (v : Z → ℝ) : Prop :=
  ∃ w : Aux (Columns C n V.H K) (axes n A Z) → ℝ, (∀ c, 0 ≤ w c) ∧
    ∀ i, ∑ j, pack 1 w (Sum.elim e v) j *
      (((program M Y K).read (i,j)).val : ℝ) = 0

variable [Nonempty I] {μ : I → ℝ} {p : Exponent} {ε' : ℝ}

theorem approximation (hk : K ≤ k) (hε : 0 < ε) (hε' : ε ≤ 1) (he : 0 ≤ ε')
    (hμ : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1)
    (hm : ∀ (ω : AcceptedWord P) c, 0 ≤ ∑ i, ShiftRows.weights V.H ω i *
      ((M c).read.value (TurnRead.pick P V k hε hε' (ω,i)) : ℝ))
    (hr : Round M Y K μ p ε') :
    Approx (fun z => (P.addr z).index) μ p ε' (jointHull P)
      {v | feasible M Y K v.1 v.2} := by
  have heq : {v | feasible M Y K v.1 v.2} =
      region (entries (K := K) id M project) (values Y project) := by
    ext ⟨e,v⟩
    exact (program_correct M Y K e v).symm
  rw [heq]
  exact of_rounds _ _ P p hμ hs he
    (fun ω => picked M Y hk hε hε' ω (hm ω)) (rounds M Y hk hr)

end IntervalSums.Signed.Gram.Grammar
