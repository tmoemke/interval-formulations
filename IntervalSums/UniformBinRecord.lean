/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinTranscript

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Endpoint records with one fixed number of slots
-/
namespace IntervalSums.Upper.Uniform
open Finset Classical Comparison
noncomputable section

namespace Record
variable {U k K : ℕ}

def pad (n : ℕ) (e : Record U k) : Record U n :=
  fun i => if h : i.val < k then e ⟨i.val,h⟩ else Request.empty U

theorem pad_iff (e : Record U k) (r : Oracle (steps U)) (hk : k ≤ K) :
    holds (pad K e) r ↔ holds e r := by
  constructor
  · intro h i
    simpa only [pad,Fin.val_castLE,dif_pos i.isLt] using h (i.castLE hk)
  intro h i
  unfold pad
  split
  · exact h _
  exact Request.empty_holds _ _

theorem card (U k : ℕ) :
    Fintype.card (Record U k) ≤ 2^((36*steps U+11)*k) := by
  unfold Record Request
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,pow_mul]
  exact Nat.pow_le_pow_left (requests_card _ _) _

end Record

abbrev Script (U r : ℕ) := Record U (Nat.clog 2 (r+1))

namespace Script
variable {U r d : ℕ} {hU : 0 < U}

def accepts (s : Seed U hU) (e : Script U r) (y : Number d) :=
  Record.holds e (truthful s y)

theorem card (U r : ℕ) :
    Fintype.card (Script U r) ≤ 2^((4608*Nat.clog 2 U+11)*Nat.clog 2 (r+1)) := by
  apply (Record.card U _).trans
  unfold steps
  rw [← Nat.mul_assoc]

end Script

namespace Incidences
variable {J : Type} [Fintype J] (g : Incidences J)
    {d U : ℕ} {hU : 0 < U} (s : Seed U hU)

def script (y : Number d) : Script U g.count :=
  Record.pad (Nat.clog 2 (g.count+1))
    (Record.log s (fun j => (g.tests d).cut (j+1)) (truthful s y)
      (Nat.clog 2 (g.levels d+1)) 0 (g.levels d))

theorem accepted (y : Number d) : Script.accepts s (g.script s y) y := by
  unfold Script.accepts script
  exact (Record.pad_iff _ _ (Nat.clog_mono_right _ (Nat.succ_le_succ (g.levels_le _)))).mpr
    (Record.valid _ _ _ _ _ _)

theorem replay {y z : Number d} (h : Script.accepts s (g.script s y) z) :
    g.script s z = g.script s y ∧ g.estimate s z = g.estimate s y := by
  unfold Script.accepts script at h
  have hc := (Record.pad_iff _ _ (Nat.clog_mono_right 2
    (Nat.succ_le_succ (g.levels_le d)))).mp h
  obtain ⟨he,hb⟩ := Record.replay _ _ _ _ _ _ _ hc
  refine ⟨congrArg (Record.pad _) he,?_⟩
  simpa only [estimate,search,locate,Nat.sub_zero] using hb

theorem accepts_iff (y z : Number d) :
    Script.accepts s (g.script s y) z ↔ g.script s z = g.script s y := by
  refine ⟨fun h => (g.replay s h).1,fun h => ?_⟩
  rw [← h]
  exact g.accepted s z

theorem estimate_of_script {y z : Number d} (he : g.script s z = g.script s y) :
    g.estimate s z = g.estimate s y :=
  (g.replay s ((g.accepts_iff s y z).mpr he)).2

end Incidences
end
end IntervalSums.Upper.Uniform
