/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmTransfer
public import IntervalSums.GridWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arm propagation on the installed monitors

At any two occupied slots on the same directed crossing the complete
verification traces agree. Their forecasts agree as well. In particular,
on a parent edge or at the meeting the second read can use a fixed
function of the first slot.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u u' P L : ℕ} {C C' : Cuts} {Ω I B : Type}

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (seed : w.2 = w'.2) (α : I → ℝ) (turn : B → Fin (2^L)) (c c' : B)

def armRead (a : r.X.Arm m u r.x) : {s // Placement.enabled w.1 s} :=
  ⟨Paths.slot colors (.inl a),enabled node d hn r hr w hw (.inl a)⟩

variable {a : r.X.Arm m u r.x} {b : r'.X.Arm m u' r'.x} (h : a.Same b)

include hr hr' hw hw' seed

include h in
theorem arm_traces :
    let D := monitor (placement node d hn) w d u α turn c
    let D' := monitor (placement node' d hn) w' d u' α turn c'
    HEq (D.actual ω (armRead node d hn r hr w hw a))
      (D'.actual ω (armRead node' d hn r' hr' w' hw' b)) := by
  exact arm_scans node node' d hn r r' hr hr' w w' hw hw' h seed α

include h in
theorem arm_forecasts :
    let D := monitor (placement node d hn) w d u α turn c
    let D' := monitor (placement node' d hn) w' d u' α turn c'
    D.forecastAt (Paths.slot colors (.inl a)) a.k (D.actual ω) =
      D'.forecastAt (Paths.slot colors (.inl b)) a.k (D'.actual ω) := by
  intro D D'
  let y := armRead node d hn r hr w hw a
  let y' := armRead node' d hn r' hr' w' hw' b
  refine (D.forecastAt_actual _ a.k (D.data y) (D.policy y) ω y rfl rfl rfl
    (HEq.refl _) rfl).trans ?_
  exact (D'.forecastAt_actual _ a.k (D.data y) (D.policy y) ω y' rfl h.distance.symm rfl
    (arm_points node node' d hn r r' hr hr' w w' hw hw' h seed).symm
    (arm_policies node node' d hn r r' hr hr' w w' hw hw' h α).symm).symm

theorem arm_up_forecast (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (a : r.X.Arm m u r.x) (ht : a.t < a.k.val) :
    let D := monitor (placement node d hn) w d u α turn c
    let D' := monitor (placement node' d hn) w' d u' α turn c'
    let s := Paths.slot colors (.inl a)
    D.forecastAt s a.k (D.actual ω) = D'.forecastAt (upSlot s) a.k (D'.actual ω) := by
  intro D D'
  dsimp only
  rw [arm_up_slot a hX hu hx ht]
  exact arm_forecasts node node' d hn r r' hr hr' w w' hw hw' seed α turn c c'
    (a.same_up hX hu hx ht)

theorem arm_back_forecast (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (a : r.X.Arm m u r.x) (ht : a.t < a.k.val) :
    let D := monitor (placement node d hn) w d u α turn c
    let D' := monitor (placement node' d hn) w' d u' α turn c'
    let s := Paths.slot colors (.inl (a.up hX hu hx ht))
    D'.forecastAt s a.k (D'.actual ω) = D.forecastAt (backSlot s) a.k (D.actual ω) :=
  (arm_forecasts node node' d hn r r' hr hr' w w' hw hw' seed α turn c c'
    (a.same_up hX hu hx ht)).symm

omit hr' hw' seed in
theorem arm_other_forecast (a : r.X.Arm m u r.x) (he : a.t = a.k.val) :
    let D := monitor (placement node d hn) w d u α turn c
    let s := Paths.slot colors (.inl a)
    D.forecastAt s a.k (D.actual ω) = D.forecastAt (otherSlot s) a.k (D.actual ω) := by
  intro D
  dsimp only
  rw [arm_other_slot a he]
  exact arm_forecasts node node d hn r r hr hr w w hw hw rfl α turn c c (a.same_other he)

end
end IntervalSums.RankData.Cuts
