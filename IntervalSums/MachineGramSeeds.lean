/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramPrime
public import IntervalSums.MachineGramHeaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing the comparison seeds and the answer patterns -/
namespace IntervalSums.Machine.GramLP
open Listing Words.Dimensions Comparison Upper.Uniform
set_option maxHeartbeats 500000

def residues (p : ℕ) (hp : 0 < p) : Listing (ZMod p) :=
  letI : NeZero p := ⟨hp.ne'⟩
  (fins p hp).rename (ZMod.finEquiv p).toEquiv

theorem residue_code (p : ℕ) (hp : 0 < p) (z : ZMod p) :
    (residues p hp).code z = ticks z.val := by
  cases p with
  | zero => omega
  | succ k => rfl

def keys (U : ℕ) (hu : 0 < U) : Listing (Key (prime U hu)) :=
  let r := residues (prime U hu) (prime_spec hu).1.pos
  r.prod r

def seeds (U : ℕ) (hu : 0 < U) : Listing (Seed U hu) :=
  (keys U hu).power (steps U)

def masks (T : ℕ) : Listing (Slot T → Option Reply) :=
  let e : ((Fin T × TestNo → Option Reply) × Option Reply) ≃ (Slot T → Option Reply) :=
    ⟨fun f => Sum.elim f.1 (fun _ => f.2),fun g => (fun i => g (.inl i),g (.inr ())),
      fun _ => rfl,fun _ => by funext j; cases j <;> rfl⟩
  let v := (fins 1024 (by decide)).option
  ((v.grid T 3).prod v).rename e

def patterns (T : ℕ) : Listing (Code T) :=
  ((bits.prod (bits.prod bits)).power T).prod (masks T)

variable {ι : Type} {R n m U T : ι → ℕ} {x : ι → Machine.Tape}

theorem scale_pt (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hb : Bound R (fun i => 2^m i)) :
    PT R x (fun i => ticks (Upper.Uniform.scale (n i) (m i))) := by
  have g := (hn.addNat (b := fun _ => 2) (PT.const hn.input _)).tickClog
  exact tick_mul (hm.powTwo.ticksNat hb)
    (tick_add g (b := fun _ => 10) (PT.const hn.input _))

theorem steps_pt (h : PT R x (fun i => field (U i))) :
    PT R x (fun i => ticks (steps (U i))) :=
  tick_mul (a := fun _ => 128) (PT.const h.input _) h.tickClog

theorem genResidues (hp : ∀ i, 0 < U i) (h : PT R x (fun i => field (U i))) :
    Generates R x (fun i => residues (U i) (hp i)) := by
  letI : ∀ i, NeZero (U i) := fun i => ⟨(hp i).ne'⟩
  exact (Generates.fins hp h).rename (fun i => (ZMod.finEquiv (U i)).toEquiv)

theorem genSeeds (hg : ∀ i, 1 < U i) (hp : ∀ i, 0 < U i)
    (h : PT R x (fun i => ticks (U i))) :
    Generates R x (fun i => seeds (U i) (hp i)) := by
  have z := genResidues (fun i => (prime_spec (hp i)).1.pos) (prime_pt hp h).countNat
  exact (z.prod z).power (steps_pt h.countNat) (fun i =>
    Nat.mul_pos (Nat.succ_pos _) (Nat.clog_pos (by decide) (hg i)))

theorem genMasks (hp : ∀ i, 0 < T i) (h : PT R x (fun i => ticks (T i))) :
    Generates R x (fun i => masks (T i)) := by
  have a := Generates.fixed h.input (fins 1024 (by decide)).option
  have g := (a.grid h (b := fun _ => 3) (PT.const h.input _) hp (fun _ => Nat.succ_pos _)).prod a
  exact g.rename (B := fun i => Slot (T i) → Option Reply) (fun _ =>
    ⟨fun f => Sum.elim f.1 (fun _ => f.2),fun g => (fun i => g (.inl i),g (.inr ())),
      fun _ => rfl,fun _ => by funext j; cases j <;> rfl⟩)

theorem genPatterns (hp : ∀ i, 0 < T i) (h : PT R x (fun i => ticks (T i))) :
    Generates R x (fun i => patterns (T i)) := by
  have a := Generates.fixed h.input (Listing.bits.prod (Listing.bits.prod Listing.bits))
  exact (a.power h hp).prod (genMasks hp h)

end IntervalSums.Machine.GramLP
