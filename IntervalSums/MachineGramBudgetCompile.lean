/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetEncode
public import IntervalSums.MachineLPCompile

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling the two reader families of one printed LP -/

namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper.NamedKey.GridFit
open TurnRead (Choice base)
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

namespace Request
variable {n : ℕ} {S A I Z C : Type} (p : Request S A I Z n)
    [Fintype I] [Nonempty I]

def m := depth 17 (1/p.ε)
def k := Size.memory p.m
def model := p.d.model p.ε p.qs p.hn p.he p.h1
abbrev Tuple := Choice p.P p.model p.k

def Builds [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    (M : C → Test p.Tuple) (Y : Z → Test p.Tuple) (q : Printed n A Z) :=
  ∃ (fc : Fintype C) (dc : DecidableEq C)
    (fn : Fintype (Grammar.Nodes n p.model.H (Scale.digits p.ε) p.k S))
    (ft : Fintype p.Tuple)
    (dn : DecidableEq (Grammar.Nodes n p.model.H (Scale.digits p.ε) p.k S))
    (dr : DecidablePred (TurnRead.base p.P p.model p.k).root),
      letI := fc
      letI := dc
      letI := fn
      letI := ft
      letI := dn
      letI := dr
      q = Grammar.emit M Y (Full.cap p.m)

end Request

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {M : (i : ι) → C i → Test (p i).Tuple}
    {Y : (i : ι) → Z i → Test (p i).Tuple}

def Auxiliary (R : ι → ℕ) (x : ι → Tape) (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i))
    (M : (i : ι) → C i → Test (p i).Tuple) :=
  ∃ (cs : (i : ι) → Input (C i)) (ck : (i : ι) → C i → Tape),
    (∀ i, Function.Injective (ck i)) ∧ PT R x (fun i => table (ck i) (cs i).data) ∧
      Single.Family R x (fun i => LPPT.tuple (p i).sk (p i).ak) ck (fun i j => (M i j).read)

def Reported (R : ι → ℕ) (x : ι → Tape) (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i))
    (Y : (i : ι) → Z i → Test (p i).Tuple) :=
  ∃ zk : (i : ι) → Z i → Tape, (∀ i, Function.Injective (zk i)) ∧
    PT R x (fun i => table (zk i) (p i).zs.data) ∧
    Single.Family R x (fun i => LPPT.tuple (p i).sk (p i).ak) zk (fun i j => (Y i j).read)

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]

theorem assemble_pt {q : (i : ι) → Printed (n i) (A i) (Z i)}
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hM : Auxiliary R x p M) (hY : Reported R x p Y)
    (hq : ∀ i, (p i).Builds (M i) (Y i) (q i)) :
    ∃ out, PT R x out ∧ ∀ i, Carries (p i).aa (p i).zs (q i) (out i) := by
  obtain ⟨cs,ck,hc,ht,hM⟩ := hM
  obtain ⟨zk,hz,hz',hY⟩ := hY
  unfold Request.Builds at hq
  choose fc dc fn ft dn dr eq using hq
  letI := fc
  letI := dc
  letI := fn
  letI := ft
  letI := dn
  letI := dr
  have hr : Bound R (resource p) := (h.output.inc 2).mul hu
  have hd := hr.trans (bDigits _ _ _ _ (fun i => (p i).he))
  have hk := hr.trans (bMemory _ _ _ _)
  have hh := compile_pt (p := p) (V := fun i => (p i).model)
    (k := fun i => (p i).k) (K := fun i => Full.cap (p i).m) (M := M) (Y := Y)
    h (fun i => (p i).d.matches (p i).ε (p i).qs (p i).hn (p i).he (p i).h1)
    (memory h) (Catalog.cap_pt (depth_pt 17 (inverse h))) hd hk hc ht hz hz' hM hY
  refine ⟨_,hh,fun i => ?_⟩
  rw [eq i]
  exact carries_emit (p i).aa (p i).zs (M i) (Y i) (cs i)

end
end IntervalSums.Machine.GramLP
