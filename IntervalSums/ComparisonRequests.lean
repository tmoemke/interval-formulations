/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ComparisonProbability

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating the probe requests

A path is specified by the three Boolean outcomes at each step. The
request code stores that path and one optional answer per slot. The
decoder has no threshold argument. All input integers and oracle
answers share the same family of requests.
-/

namespace IntervalSums.Comparison
open Finset

abbrev TestNo := Fin 3
abbrev Slot (T : ℕ) := (Fin T × TestNo) ⊕ Unit
abbrev Probe (T : ℕ) := (Fin T × TestNo × ℕ) ⊕ ℕ
abbrev Reply := Fin 1024
abbrev Oracle (T : ℕ) := Probe T → Reply

variable {p d T h : ℕ}

def lengthAt (c : Cell) : TestNo → ℕ
  | 0 => c.start
  | 1 => c.stop
  | 2 => c.mid

def truthful (t : Tape p T) (y : Number d) : Oracle T
  | .inl (i,_,e) => probe (t i) y e
  | .inr e => if bit y e then 1 else 0

def check (t : Tape p T) (a : Number d) (r : Oracle T) (i : Fin T) (c : Cell) (j : TestNo) :=
  decide (lengthAt c j ≤ d) &&
    decide (r (.inl (i,j,lengthAt c j)) = probe (t i) a (lengthAt c j))

def plan (t : Tape p T) (a : Number d) (r : Oracle T) : Plan T :=
  fun i c => (check t a r i c 0,check t a r i c 1,check t a r i c 2)

def run (h : ℕ) (t : Tape p T) (a : Number d) (r : Oracle T) :=
  let e := finalIndex h (plan t a r)
  finish d e (decide (r (.inr e) = 1))

theorem run_truthful (h : ℕ) (t : Tape p T) (y a : Number d) :
    run h t a (truthful t y) = outcome h y (actual y a t) := by
  have he : plan t a (truthful t y) = actual y a t := rfl
  unfold run
  rw [he]
  simp [truthful,outcome]

def trace (h : ℕ) : {T : ℕ} → Plan T → State → Fin T → Cell
  | 0, _, _ => Fin.elim0
  | _+1, f, s => Fin.cons (current h s)
      (trace h (Fin.tail f) (step h s (f 0 (current h s))))

theorem replay {f g : Plan T} {s : State}
    (he : ∀ i, g i (trace h f s i) = f i (trace h f s i)) :
    trace h g s = trace h f s ∧ walk h g s = walk h f s := by
  induction T generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ T ih =>
    have hz : g 0 (current h s) = f 0 (current h s) := by simpa [trace] using he 0
    let s' := step h s (f 0 (current h s))
    obtain ⟨ht,hw⟩ := ih (f := Fin.tail f) (g := Fin.tail g) (s := s') (by
      intro i
      simpa only [s',trace,Fin.cons_succ,Fin.tail_def] using he i.succ)
    unfold s' at ht hw
    rw [trace,trace,walk,walk,hz,ht,hw]
    exact ⟨rfl,rfl⟩

def addresses (h : ℕ) (f : Plan T) : Slot T → Probe T
  | .inl (i,j) => .inl (i,j,lengthAt (trace h f [] i) j)
  | .inr _ => .inr (finalIndex h f)

/-- Changing any replies outside the realized set of probes leaves
both the output and the complete path unchanged. -/
theorem only_reads (h : ℕ) (t : Tape p T) (a : Number d) (r r' : Oracle T)
    (he : ∀ u, r' (addresses h (plan t a r) u) = r (addresses h (plan t a r) u)) :
    run h t a r' = run h t a r ∧ addresses h (plan t a r') = addresses h (plan t a r) := by
  have hp (i) :
      plan t a r' i (trace h (plan t a r) [] i) = plan t a r i (trace h (plan t a r) [] i) := by
    let c := trace h (plan t a r) [] i
    have hc (j) : check t a r' i c j = check t a r i c j := by
      have hh : r' (.inl (i,j,lengthAt c j)) = r (.inl (i,j,lengthAt c j)) := he (.inl (i,j))
      rw [check,check,hh]
    exact Prod.ext (hc 0) (Prod.ext (hc 1) (hc 2))
  obtain ⟨ht,hw⟩ := replay (g := plan t a r') hp
  have hi : finalIndex h (plan t a r') = finalIndex h (plan t a r) := by rw [finalIndex,hw]; rfl
  constructor
  · have hh : r' (.inr (finalIndex h (plan t a r))) = r (.inr (finalIndex h (plan t a r))) :=
      he (.inr ())
    simp only [run,hi,hh]
  funext u
  rcases u with ⟨i,j⟩|u <;> simp [addresses,ht,hi]

abbrev Code (T : ℕ) := (Fin T → Outcomes) × (Slot T → Option Reply)

def path (o : Fin T → Outcomes) : Plan T := fun i _ => o i

def decode (h : ℕ) (w : Code T) (u : Slot T) : Option (Probe T × Reply) :=
  (w.2 u).map (fun r => (addresses h (path w.1) u,r))

private instance : DecidableEq (Slot T → Option (Probe T × Reply)) :=
  fun f g => decidable_of_iff (∀ u, f u = g u) funext_iff.symm

/-- Enumerates the requests, allowing different codes for the same
decoded request. A missing slot is represented by `none`. -/
def requests (h T : ℕ) :=
  (univ : Finset (Code T)).image (decode h)

theorem encodes (h : ℕ) (f : Plan T) (mask : Slot T → Option Reply) :
    (fun u => (mask u).map (fun r => (addresses h f u,r))) ∈ requests h T := by
  let o (i : Fin T) := f i (trace h f [] i)
  obtain ⟨ht,hw⟩ := replay (h := h) (s := []) (f := f) (g := path o) (fun _ => rfl)
  have he : addresses h (path o) = addresses h f := by
    funext u
    rcases u with ⟨i,j⟩|u <;> simp [addresses,ht,finalIndex,hw]
  exact mem_image.mpr ⟨(o,mask),mem_univ _,by funext u; simp [decode,he]⟩

theorem slots_card (T : ℕ) : Fintype.card (Slot T) = 3*T+1 := by
  simp [Slot,TestNo,Nat.mul_comm]

theorem code_card (T : ℕ) : Fintype.card (Code T) ≤ 2^(36*T+11) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,slots_card]
  have ho : Fintype.card Outcomes = 2^3 := by simp [Outcomes]
  have hr : Fintype.card (Option Reply) ≤ 2^11 := by simp [Reply]
  rw [ho]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)).trans
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem requests_card (h T : ℕ) : (requests h T).card ≤ 2^(36*T+11) := by
  apply card_image_le.trans
  rw [card_univ]
  exact code_card _

theorem requests_poly {U : ℕ} (hU : 1 < U) :
    (requests (Nat.clog 2 U) (steps U)).card ≤ 2^11 * (2*U)^4608 := by
  apply (requests_card _ _).trans
  have hh : 0 < Nat.clog 2 U := by
    have hu := Nat.le_pow_clog (by decide : 1 < 2) U
    by_contra! h
    rw [show Nat.clog 2 U = 0 by omega,pow_zero] at hu
    omega
  have hw : 2^Nat.clog 2 U ≤ 2*U := by
    have hp := Nat.pow_pred_clog_lt_self 2 hU
    rw [← Nat.succ_pred_eq_of_pos hh,pow_succ']
    exact Nat.mul_le_mul_left 2 hp.le
  rw [show 36*steps U+11 = 11 + Nat.clog 2 U * 4608 by unfold steps; omega,pow_add,pow_mul]
  apply Nat.mul_le_mul_left
  gcongr

end IntervalSums.Comparison
