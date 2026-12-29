/- SPDX-License-Identifier: Apache-2.0 -/
import IntervalSums.Model

namespace IntervalSums.CutGraph

/-- Edges at cut zero may be dummy edges. Distinct edges can share endpoints. -/
structure Layered (V G : Type) (n : ℕ) where
  src : G → V
  dst : G → V
  start : G → Prop
  final : G → Prop
  allowed : Fin (n+1) → G → Prop

def Layered.Legal {V G : Type} {n : ℕ} (F : Layered V G n)
    (stream : Fin (n+1) → G) : Prop :=
  F.start (stream 0) ∧ (∀ j, F.allowed j (stream j)) ∧
  (∀ j : Fin n, F.dst (stream j.castSucc) = F.src (stream j.succ)) ∧
  F.final (stream (Fin.last n))

end IntervalSums.CutGraph
