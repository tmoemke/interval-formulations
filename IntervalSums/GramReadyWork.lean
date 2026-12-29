/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramWork
public import IntervalSums.GramReadyInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Work of the matrix computation for the two assembled tables

The remaining size hypothesis counts columns, including the main
transcripts. The cost here is the Gram recurrence and the dense
coefficient table. Constructing the input tests is a separate charge.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed Direct

set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
set_option quotPrecheck false

variable {N L b c n M : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] [Fintype S] [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool)

local notation "V₀" => d.model ε q hn he he'
local notation "m₀" => Upper.height 17 (1/(ε:ℝ))

omit [DecidableEq A] [DecidableEq Z] in
private theorem room (C₀ L : ℕ) (p : Exponent)
    (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) :
    Allowance (Time.B n N ε p C₀ + L) n (V₀).H m₀ := by
  have hB := (Time.enumeration n N ε p C₀).trans (Nat.le_add_right _ L)
  exact (Grammar.resources_sq V₀ (by exact_mod_cast he) (by exact_mod_cast he')
    (by omega) (by omega) (by omega) (by omega) hB).toAllowance

variable [Fintype (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ)))]
    [DecidableEq (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ)))]
    [Fintype (Grammar.Nodes n (d.model ε q hn he he').H (Scale.digits ε) (Grammar.memoryAt (ε:ℝ)) S)]
    [DecidableEq (Grammar.Nodes n (d.model ε q hn he he').H (Scale.digits ε) (Grammar.memoryAt (ε:ℝ)) S)]
    [DecidablePred (TurnRead.base P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))).root]

variable (C₀ v r : ℕ) (p : Exponent)
local notation "rate₀" => (1/(ε:ℝ) * Upper.rate p n (1/(ε:ℝ)))
local notation "deg" => Grammar.workDegree C₀ readerPower v r
local notation "size₀" => (2:ℝ)^((C₀:ℝ) * rate₀) * (N:ℝ)^C₀
local notation "cost₀" => (2:ℝ)^((deg:ℝ) * rate₀) * (L:ℝ)^deg

section Local

variable (Q : FullPlan n (Upper.height 17 (1/(ε:ℝ))) M
      (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : FullGate n (Upper.height 17 (1/(ε:ℝ))) M
      (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
local notation "C" => FullColumn Q ⊕ Extra (Upper.height 17 (1/(ε:ℝ))) M P V₀ μ hμ weighted
variable [Fintype (FullColumn Q ⊕
      Extra (Upper.height 17 (1/(ε:ℝ))) M P (d.model ε q hn he he') μ hμ weighted)]
    [DecidableEq (FullColumn Q ⊕
      Extra (Upper.height 17 (1/(ε:ℝ))) M P (d.model ε q hn he he') μ hμ weighted)]

theorem local_work (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hC : (Fintype.card C:ℝ) ≤ size₀)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w, GateFit m₀ (g t w)) :
    Grammar.Work (V := V₀) (localTests d ε q hn he he' hμ weighted Q g)
      (score d ε q hn he he' weighted m₀ M) m₀ cost₀ r L :=
  Grammar.work_bound (V := V₀) C₀ readerPower v r p _ _ hn' hN
    (by exact_mod_cast he) (by exact_mod_cast he') hi hs ha hz hL hC hc
    (local_ready d ε q hn he he' hμ weighted Q g hb ho
      (room d ε q hn he he' C₀ L p hn' hN hi hs ha hz) hg)

end Local

section Coded

variable (Q : CodedPlan n (Upper.height 17 (1/(ε:ℝ))) M
      (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
    (g : CodedGate n (Upper.height 17 (1/(ε:ℝ)))
      (TurnRead.Choice P (d.model ε q hn he he') (Grammar.memoryAt (ε:ℝ))))
local notation "C" => CodedColumn Q ⊕ CompressedExtra P V₀ μ hμ (Upper.height 17 (1/(ε:ℝ))) M
variable [Fintype (CodedColumn Q ⊕
      CompressedExtra P (d.model ε q hn he he') μ hμ (Upper.height 17 (1/(ε:ℝ))) M)]
    [DecidableEq (CodedColumn Q ⊕
      CompressedExtra P (d.model ε q hn he he') μ hμ (Upper.height 17 (1/(ε:ℝ))) M)]

theorem coded_work (hn' : 2 ≤ n) (hN : n ≤ N)
    (hi : Fintype.card I ≤ N) (hs : Fintype.card S ≤ N) (ha : Fintype.card A ≤ N)
    (hz : Fintype.card Z ≤ N) (hL : N ≤ L)
    (hC : (Fintype.card C:ℝ) ≤ size₀)
    (hb : d.toData.Size ε b) (ho : d.toData.Oracle b c (Fintype.card I))
    (hc : c ≤ L^v) (hg : ∀ t w s e, GateFit m₀ (g t w s e)) :
    Grammar.Work (V := V₀) (codedTests d ε q hn he he' hμ Q g)
      (score d ε q hn he he' false m₀ M) m₀ cost₀ r L :=
  Grammar.work_bound (V := V₀) C₀ readerPower v r p _ _ hn' hN
    (by exact_mod_cast he) (by exact_mod_cast he') hi hs ha hz hL hC hc
    (coded_ready d ε q hn he he' hμ Q g hb ho
      (room d ε q hn he he' C₀ L p hn' hN hi hs ha hz) hg)

end Coded
end IntervalSums.TurnRead.Physical.Build.Closed
