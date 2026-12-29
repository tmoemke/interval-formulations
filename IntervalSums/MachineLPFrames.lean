/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPGates
public import IntervalSums.MachineGramEndpointTables

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Emitting and reading the columns of a frame -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

def Request.frame {S A I Z : Type} {n : ℕ} [Fintype I] [Nonempty I]
    (p : Request S A I Z n) (M : ℕ) (w : Bool) : CodedPlan n p.m M p.Tuple :=
  FramePlan.coded (p.d.coords p.ε p.qs w) M

structure Frames (R : ι → ℕ) (x : ι → Tape)
    (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) (M : ι → ℕ) (w : ι → Bool) where
  rows : ∀ i v W, Input (((p i).frame (M i) (w i) v W).Column)
  code : ∀ i v W, ((p i).frame (M i) (w i) v W).Column → Tape
  inj : ∀ i v W, Function.Injective (code i v W)
  write : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (v : (i : κ) → (p (ix i)).Tuple)
    (W : (i : κ) → Skeleton (n (ix i)) (p (ix i)).m 16),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => LPPT.tuple (p (ix i)).sk (p (ix i)).ak (v i)) →
    PT (R ∘ ix) y (fun i => (skeletons (n (ix i)) (p (ix i)).m).code (W i)) →
    PT (R ∘ ix) y (fun i => table (code (ix i) (v i) (W i)) (rows (ix i) (v i) (W i)).data)
  read : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (v : (i : κ) → (p (ix i)).Tuple)
    (W : (i : κ) → Skeleton (n (ix i)) (p (ix i)).m 16)
    (j : (i : κ) → ((p (ix i)).frame (M (ix i)) (w (ix i)) (v i) (W i)).Column),
    PT (R ∘ ix) y (x ∘ ix) →
    PT (R ∘ ix) y (fun i => LPPT.tuple (p (ix i)).sk (p (ix i)).ak (v i)) →
    PT (R ∘ ix) y (fun i => (skeletons (n (ix i)) (p (ix i)).m).code (W i)) →
    PT (R ∘ ix) y (fun i => code (ix i) (v i) (W i) (j i)) →
    Ready (T := fun i => (p (ix i)).Tuple) (R ∘ ix) y (fun i => LPPT.tuple (p (ix i)).sk (p (ix i)).ak)
      (fun i => ((p (ix i)).frame (M (ix i)) (w (ix i)) (v i) (W i)).read (j i))

end
end IntervalSums.Machine.GramLP
