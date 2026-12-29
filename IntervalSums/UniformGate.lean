/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformFixed
public import IntervalSums.UniformFamilyKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Positivity of every coded layout from a single table

Both the objective and the comparison seed can be chosen after the
signed vector on accepted words is given.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Upper Upper.Uniform Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hn : 0 < n) (m M : ℕ)

local notation "ord" => installed P V hε hε' μ hμ false hn 0 (blankRaw P V m M)
local notation "choices" => Choice P V (Size.memory m)
local notation "trees" => pick P V (Size.memory m) hε hε'


open Direct Signed

private theorem encode_twice {n m M e : ℕ} (r : EndpointRule)
    (level : Fin e → Source m → ℕ) (ref : Fin e → Source m → ℝ)
    (x : FullKey n m M e) :
    (EndpointMode.coded r).encode level ref
      ((EndpointMode.ordinary false).encode level ref x) =
    (EndpointMode.coded r).encode level ref x := by
  funext j k
  simp only [EndpointMode.encode]
  split
  · rfl
  cases x j k <;> rfl

local notation "storage" => fixedFamily P V hε hε' μ hμ hn m M
local notation "site" => fun v : choices => placement P V hε hε' v μ hμ false hn m
set_option quotPrecheck false
local notation "refAt" => fun v : choices => fun b i =>
  ((site) v).coord b i (((site) v).ref b i)
local notation "keyAt" => fun v ω => (ord).catalogue.choose ω v
local notation "dataAt" => heights P V μ hμ false
set_option quotPrecheck true

def fixedKeys := key_table (storage) trees (refAt) (keyAt)

variable (α : I → ℝ) (s : Site.CoverSeed n m)
local notation "codeAt" => EndpointMode.coded (Site.rule (dataAt) α s)
local notation "adapted" => installed P V hε hε' μ hμ codeAt hn α (blankRaw P V m M)

theorem key_eq (v : Choice P V (Size.memory m))
    (ω : AcceptedWord P × Fin (2^V.H)) :
    (adapted).catalogue.choose ω v =
      newKey ((site) v).height ((refAt) v) dataAt α s ((keyAt) v ω) := by
  change (placement P V hε hε' v μ hμ codeAt hn m).choose M ω =
    newKey _ _ _ _ _ ((placement P V hε hε' v μ hμ false hn m).choose M ω)
  rw [coded_placement]
  exact (encode_twice (Site.rule dataAt α s) ((site) v).height ((refAt) v)
    (ExpandedPositions.pack ((refAt) v) (((site) v).entry ω) M)).symm

variable [Fintype A] [Fintype S] [Fintype Z] (a : AcceptedWord P → Z → ℕ) (g : Z → ℕ)

def fixedRecords :=
  Program.compactRecords P m a g (fixedKeys P V hε hε' μ hμ hn m M)

omit [Fintype A] [Fintype S] [Fintype Z] in
theorem fixed_nonneg (ω : AcceptedWord P) (c : Program.Compact m Z (Table (storage))) :
    0 ≤ fixedRecords P V hε hε' μ hμ hn m M a g ω c :=
  Program.compact_nonneg P m a g _ (key_nonneg (storage) trees (refAt) (keyAt)) ω c

omit [Fintype S] [Fintype Z] in
theorem fixed_positive {p : AcceptedWord P → ℝ}
    (hp : Positive p (fixedRecords P V hε hε' μ hμ hn m M a g)) :
    Positive p (Program.records P ((adapted).catalogue.layout trees) a g) := by
  have he := key_observable (storage) trees (refAt) (keyAt)
    (fun v => ((site) v).height) dataAt α s (adapted).catalogue
    (fixed_agrees P V hε hε' μ hμ hn m M (Site.rule dataAt α s) α)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun v ω _ => key_eq P V hε hε' μ hμ hn m M α s v ω)
  exact Program.compact_positive P m a g _ _ he hp

end
end IntervalSums.TurnRead.Physical
