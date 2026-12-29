/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandBalance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport along the original path of one test

Mark just the states on the route of a fixed test. Extra copies of a
pivot need not follow this route. When at most one child continues the
route, summing the state equations identifies the mass at the starts
with that at the terminals. The test can include a fixed raw request
as well as the visible descriptor and the probe transcript.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Flow System
noncomputable section

variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J] (G : System S J)

namespace Route
variable (active : S → Prop) (f : J → ℝ)

def carries (j : J) (p : Port) := ∃ i, G.port j p = some i ∧ active i

def onward (j : J) := carries G active j .left ∨ carries G active j .right

def starts (j : J) := ¬ carries G active j .source ∧ onward G active j

def endsAt (j : J) := carries G active j .source ∧ ¬ onward G active j

def uniquePath : Prop :=
  ∀ j, f j ≠ 0 → carries G active j .left → ¬ carries G active j .right

theorem at_port (p : Port) :
    (∑ i with active i, portSum G i p f) =
    ∑ j, if carries G active j p then f j else 0 := by
  unfold portSum
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  cases he : G.port j p with
  | none => simp [he,carries]
  | some i => simp [he,carries]

theorem transport (hu : uniquePath G active f)
    (h : ∀ i, active i → Conserved G i f) :
    (∑ j with starts G active j, f j) = ∑ j with endsAt G active j, f j := by
  have eq := sum_congr (s₁ := univ.filter active) rfl (fun i hi => h i (mem_filter.mp hi).2)
  change (∑ i with active i, portSum G i .source f) =
    ∑ i with active i, (portSum G i .left f + portSum G i .right f) at eq
  rw [sum_add_distrib,at_port,at_port,at_port] at eq
  rw [sum_filter,sum_filter]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ j, (((if carries G active j .left then f j else 0) +
              (if carries G active j .right then f j else 0)) -
              (if carries G active j .source then f j else 0)) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases hz : f j = 0
        · simp [hz]
        by_cases hl : carries G active j .left
        · have hr := hu j hz hl
          by_cases hs : carries G active j .source <;> simp [starts,endsAt,onward,hl,hr,hs]
        by_cases hr : carries G active j .right <;> by_cases hs : carries G active j .source <;>
          simp [starts,endsAt,onward,hl,hr,hs]
    _ = 0 := by rw [sum_sub_distrib,sum_add_distrib,eq,sub_self]

/-- The two evaluations can have different conditional masses. Agreement
at the physical verifiers suffices after summing over the starts. -/
theorem verifier (g : J → ℝ) (hf : uniquePath G active f) (hg : uniquePath G active g)
    (bf : ∀ i, active i → Conserved G i f) (bg : ∀ i, active i → Conserved G i g)
    (hv : ∀ j, endsAt G active j → f j = g j) :
    (∑ j with starts G active j, f j) = ∑ j with starts G active j, g j := by
  rw [transport G active f hf bf,transport G active g hg bg]
  exact sum_congr rfl fun j hj => hv j (mem_filter.mp hj).2

variable {m d U a b s : ℕ} {hU : 0 < U} {x : Anchor.Search.Requests} {C : Type}
    {D : Finset (Fin x.size) → Type} [∀ K, Fintype (D K)]
    (L : J → Rows C x s b U D) (t : Seed U hU) (F : Scale x m a b s)
    (P : ∀ K, D K → Fin x.size → Rule d) {K : Finset (Fin x.size)}

/-- Specialize to a descriptor and any test of its proxy positions.
A fixed raw observation may be included in the original rows. -/
theorem read (hk : K.card ≤ s) (test : D K → (Fin x.size → ℝ) → ℝ)
    (hb : ∀ i, active i → Balanced L G i K)
    (hu : uniquePath G active (fun j => ∑ u, (measures (L j) t F P K u).avg (test u))) :
    (∑ j with starts G active j, ∑ u, (measures (L j) t F P K u).avg (test u)) =
     ∑ j with endsAt G active j, ∑ u, (measures (L j) t F P K u).avg (test u) :=
  transport G active _ hu (fun i hi => avg_balance L t F P hk (hb i hi) test)

end Route
end
end IntervalSums.Comparison.Pivot.Band
