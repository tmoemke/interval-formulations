/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedData
public import IntervalSums.AdaptiveCapCommon
public import IntervalSums.MachineVectorNamedTapes
public import IntervalSums.AdaptiveTrimPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The rational data for both directions of incidence
Only one coordinate is needed. Its exact prefix bound at position j is j.
The graph of reports is built before any service decisions are made.
-/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal
noncomputable section

structure Raw (V G I : Type) (n : ℕ) [Fintype I] where
  X : MixedService.Input V G I n
  ε : ℚ
  pos : 0 < ε
  one : ε ≤ 1
  μ : I → ℚ
  positive : ∀ i, 0 < μ i
  norm : ∑ i, μ i = 1
  scale : I → ℚ
  scale_eq : ∀ i, (scale i : ℝ) = X.scale i
  value : I → ℚ → ℚ
  score_eq : ∀ i t, t ∈ Set.Icc (0:ℚ) 1 → (value i t : ℝ) = X.f i t
  check : Fin (n+1) → G → Bool
  checks : X.graph.Checks check
  vs : Enumerate.Input V
  gs : Enumerate.Input G
  node : V → Tape
  edge : G → Tape
  key : I → Tape
  scoreCode : I → Tape
  ni : Function.Injective node
  ei : Function.Injective edge
  ki : Function.Injective key

def singleton : Enumerate.Input Unit := ⟨[()],by simp,fun _ => by simp⟩
def empty : Enumerate.Input Empty := ⟨[],by simp,fun a => a.elim⟩
def questions (I : Type) [Fintype I] : Enumerate.Input I :=
  ⟨MixedPivot.ordered I,Finset.nodup_toList _,fun _ => by simp [MixedPivot.ordered]⟩

namespace Raw
variable {V G I : Type} {n B : ℕ} [Fintype I] (p : Raw V G I n)

def μR (i : I) := (p.μ i : ℝ)
theorem normalized : ∑ i, p.μR i = 1 := by unfold μR; exact_mod_cast p.norm
theorem posR (i : I) : 0 < p.μR i := by unfold μR; exact_mod_cast p.positive i

def rational : CutConstruct.Problem G Unit I Empty n where
  query := Empty.elim
  cut := Empty.elim
  a := p.X.a
  b := p.X.b
  scale _ := p.scale
  w := Empty.elim
  orig _ _ := 0
  score := Empty.elim

def base : Base (p.X.data.build (p.ε/2 : ℚ)) V G where
  graph := p.X.graph
  arc y := y.val
  legal z := ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  inc _ e _ := (p.X.opening e).toNat
  step y _ j := by
    change p.X.pref y (j.val+1) = p.X.pref y j.val + (p.X.opening (y.val j.succ)).toNat
    simp only [MixedService.Input.pref,CutCounters.prefixCount]
    rw [MixedService.Input.event, dif_pos (show j.val+1 ≤ n from j.isLt)]
    rfl

def source : Signed V G p.X.Path Unit I Empty Unit n where
  X := p.X.data
  Z := p.rational
  ε := p.ε/2
  P := p.base
  label := Empty.elim
  check := p.check
  cs := singleton
  gs := p.gs
  qs := questions I
  ds := empty
  ck _ := []
  key := p.key
  node := p.node
  edge := p.edge
  code := Empty.elim
  ck_inj := fun _ _ _ => Subsingleton.elim _ _
  key_inj := p.ki
  node_inj := p.ni
  edge_inj := p.ei
  positive := half_pos p.pos
  atMostOne := by linarith [p.one]
  models := ⟨rfl,rfl,rfl,rfl,fun _ => p.scale_eq,fun d => d.elim⟩
  reads := by intro _ d; exact d.elim
  checks := p.checks

theorem accuracy : (p.source.ε : ℝ) = (p.ε:ℝ)/2 := by
  change ((↑(p.ε/2 : ℚ)) : ℝ) = _
  rw [Rat.cast_div,Rat.cast_ofNat]

def asks (i : I) := Frame.encode (p.key i) (Frame.encode (field (p.X.a i))
  (Frame.encode (field (p.X.b i)) (ratField (p.μ i))))

def input :=
  Frame.encode (VectorLP.data p.source)
    (Frame.encode (VectorLP.weights p.source p.μ)
    (Frame.encode (table p.node p.vs.data)
    (Frame.encode (assoc p.edge (fun e => [p.X.opening e]) p.gs.data)
    (Frame.encode (table p.asks (MixedPivot.ordered I))
      (assoc p.key p.scoreCode (MixedPivot.ordered I))))))

def charge (T : Tables Unit I) (e : Letter G n B) :=
  VectorLP.penalty p.source T p.μ e.1 e.2

theorem charge_eq (T : Tables Unit I) (e : Letter G n B) :
    (p.charge T e : ℝ) = p.X.readPrice p.ε T p.μR e := by
  rw [charge,VectorLP.penalty_eq]
  unfold MixedService.Input.readPrice
  change price (p.source.X.build p.source.ε) T p.μR e.1.val e.2.2.1 e.2.2.2 =
    price (p.X.machine p.ε) T p.μR e.1.val e.2.2.1 e.2.2.2
  rw [p.accuracy]; rfl

end Raw
end
end IntervalSums.ReportRaw
