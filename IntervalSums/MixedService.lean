/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedTransfer
public import IntervalSums.ServiceBase
public import IntervalSums.CutParameters
public import IntervalSums.CutGraph

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Theorem 17. Requests and the graph of local reports

The original solution contains one path and one binary service vector.
The prefix counters run on the opening bits of that path. A passing row
gives the claimed error at every possible opening pivot, without choosing
a preferred pivot when constructing the table.
-/

namespace IntervalSums.MixedService
open CutGraph CutPaths CutLocal CutParameters CutCounters Service MixedTransfer
noncomputable section

structure Input (V G I : Type) (n : ℕ) where
  graph : Layered V G n
  opening : G → Bool
  a : I → ℕ
  b : I → ℕ
  u : ℕ → ℕ
  scale : I → ℝ
  f : I → ℝ → ℝ
  hab : ∀ i, a i < b i
  hbn : ∀ i, b i ≤ n
  hs : ∀ i, 0 < scale i
  range : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → f i t ∈ Set.Icc (0 : ℝ) 1
  lip : ∀ i s t, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
    |f i s - f i t| ≤ |s-t|

abbrev PathCoord (G : Type) (n : ℕ) := (Fin (n+1) × G) ⊕ Fin (n+1)
abbrev Exact (G I : Type) (n : ℕ) := PathCoord G n ⊕ I

variable {V G I : Type} {n B : ℕ} (X : Input V G I n)

abbrev Input.Path := {z // X.graph.Legal z}

def Input.event (y : X.Path) (j : ℕ) :=
  if h : j ≤ n then X.opening (y.val ⟨j,Nat.lt_succ_of_le h⟩) else false

abbrev Input.pref (y : X.Path) := prefixCount (X.event y)

def Input.hits (y : X.Path) (i : I) := X.pref y (X.b i) - X.pref y (X.a i)

def Input.Lit (y : X.Path) (z : I → Bool) : Prop :=
  ∀ i, z i = true → 0 < X.hits y i

def Input.gain (y : X.Path) (i : I) :=
  X.f i (clip ((X.hits y i : ℝ) / X.scale i))

/-- Keep the arc and the bit at each layer, including the fixed dummy layer. -/
def Input.coord (y : X.Path) : PathCoord G n → ℝ := by
  classical
  exact Sum.elim (fun d => if y.val d.1 = d.2 then 1 else 0)
    (fun j => bit (X.opening (y.val j)))

variable [Fintype I]

def Input.problem (d : ℕ) :
    Problem (X.Path × (I → Bool)) (Exact G I n) I where
  inner y := X.Lit y.1 y.2 ∧ Fits n X.a X.b (fun j => X.u j - d) y.2 ∧
    ∀ j, 1 ≤ j → j ≤ n → d ≤ X.u j
  outer y := X.Lit y.1 y.2 ∧ Fits n X.a X.b X.u y.2
  exact y := Sum.elim (X.coord y.1) (fun i => bit (y.2 i))
  reward y i := bit (y.2 i) * X.gain y.1 i


end
end IntervalSums.MixedService
