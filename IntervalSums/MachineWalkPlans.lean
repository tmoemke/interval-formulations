/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWalkFill
public import IntervalSums.MachineGramRequests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Enumerating the cut vectors and shared request lists -/
namespace IntervalSums.Machine.Physical.Walk
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Batch Budget Upper.Uniform Finset Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Words.Dimensions Single
variable {ι : Type} {R P L U a D s b : ι → ℕ} {x : ι → Machine.Tape}
    {K : (i : ι) → Finset (Fin (P i))} {t : (i : ι) → Plan (P i) (L i) (U i)}
    {i : (k : ι) → Fin (P k)} {j : (k : ι) → Fin (L k)}

def label {P L U : ℕ} : Plan P L U → Machine.Tape :=
  pairKey sorted (vec (fun _ => Probes.request))

def stream (L U : ℕ) := (Probes.requests U).power L

def plans (P L U : ℕ) : Enumeration (Plan P L U) :=
  (Enumerate.rows (L+1) (P+1)).prod (stream L U).values

theorem requests (hu : PT R x (fun k => ticks (U k))) :
    PT R x (fun k => (Probes.requests (U k)).tape) := by
  apply ((PT.const hu.input (field 1)).ltNat hu.countNat).split
  · have v := hu.pull (fun i : {k // decide (1 < U k) = false} => i.val)
    apply ((v.same (PT.const v.input (ticks 0))).ite (PT.const v.input (Probes.requests 0).tape)
      (PT.const v.input (Probes.requests 1).tape)).eq
    intro k
    have hh := of_decide_eq_false k.property
    change ¬1 < U k at hh
    rcases (show U k = 0 ∨ U k = 1 by omega) with e|e <;> simp [e,ticks] <;> exact congrArg (fun m => (Probes.requests m).tape) e.symm
  · exact Probes.requests_pt (fun k => of_decide_eq_true k.property) (hu.pull Subtype.val)

theorem stream_pt (hl : PT R x (fun k => ticks (L k))) (hu : PT R x (fun k => ticks (U k)))
    (hb : Bound R (fun k => 2^(L k*(36*steps (U k)+11)))) :
    PT R x (fun k => (stream (L k) (U k)).tape) := by
  have v : Listing.Generates R x (fun k => stream (L k) (U k)) :=
    Listing.Generates.pi hl (fun ix _ _ hy _ _ => requests (hy.comp (hu.pull ix)))
  apply v
  apply hb.mono
  intro k
  rw [Listing.count_eq,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (requests_card _ _) _

theorem generate (ha : PT R x (fun k => ticks (a k))) (hs : PT R x (fun k => ticks (s k)))
    (hb : PT R x (fun k => ticks (b k))) (hu : PT R x (fun k => ticks (U k)))
    (h : Room R a D s b U) :
    PT R x (fun k => table label (plans (perfect (a k)).size (walks (s k) (b k)) (U k)).entries) := by
  have hp := perfect_pt ha h.pivots
  have hl := walks_pt hs hb
  have one := PT.const ha.input (ticks 1)
  have hc := Catalog.rows_pt (tick_add hl one) (tick_add hp one)
    (fun _ => Nat.succ_pos _) (((h.full.mul h.walk).scale 4).mono (by
      intro k
      rw [Enumeration.length]
      apply le_trans (ListCode.card_le (b := 0) (a := walks (s k) (b k)+1) _
        (by rw [pow_zero,mul_one]))
      rw [zero_mul,add_zero,perfect_size,Nat.sub_add_cancel (Nat.two_pow_pos _)]
      rw [show 4 = 2^2 by rfl,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)))
  exact hc.depProduct (stream_pt hl hu h.vis)

def values {a s : ℕ} (K : Physical.Key a s) (b U : ℕ)
    (hg : 0 < s → 2^a ≤ s*2^b) :
    Enumerate.Input ↥(visible (perfect a) s b U K.val) :=
  image (plans (perfect a).size (walks s b) U).entries (fun w => some (fill K hg w))
    (by intro v; obtain ⟨t,rfl⟩ := onto K hg v; exact ⟨t,(plans ..).listed t,rfl⟩)

end
end IntervalSums.Machine.Physical.Walk
