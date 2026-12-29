/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPPrepare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Printing the common formulation on four tapes

The first block gives the expanded arc names, the two output maps
and the budget. The second is the scalar LP over these same expanded
arcs. The two norms and both accuracies may vary independently.
-/

namespace IntervalSums.Machine.JointLP
open Words Mixed CutPaths CutCompose Multitape SumProgram
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {ι : Type} {n : ι → ℕ}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [∀ i, Fintype (Z i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Exponent)
    (hν : ∀ i j, 0 < (a i).ν j)

def evaluator := ScalePT.Evaluates (fun i => (a i).d.score) (fun i => (a i).code)

def Readers := ∀ (T : (i : ι) → Tables (C i) (I i)) (ω : (i : ι) → I i → ℚ) (δ : ι → ℚ),
  let b := query p a r T ω δ
  GramLP.Readers (GramLP.resource b) (fun i => (b i).input) b (fun i j => (hν i j).le)

def Output (v : ℕ) (i : ι) (out : Tape) :=
  let z := (p i).canonical
  let B := VectorLP.bits z (r i)
  let H := (a i).hull z
  let address := fun t => ((a i).W.addr t).index
  let Covers := JointCover address (a i).ν (a i).power.real (a i).η z.X.query
    (fun q => (μ i q:ℝ)) (r i) z.ε (E := CutGraph.Layered.Marginal (G i) (n i))
  ∃ (T : Tables (C i) (I i)) (ω : I i → ℚ) (δ : ℚ) (y : Tape),
    let F := VectorLP.program z B T ω δ
    let b := (a i).request z B T ω δ
    let M := b.matrix (fun j => (hν i j).le)
    let L := CutCompose.project ((F.out VectorLP.unit).comp (CutJoint.curry _ (n i))) δ M.region
    out = Frame.encode F.encode y ∧ GramLP.Carries b.aa b.zs M y ∧
      (∀ m, M.Correct b.P b.μ b.power.real b.ε b.countBound (b.workBound v m) m b.L) ∧
      Covers H L ∧ Covers L H

theorem solve (he : Signed.evaluator p) (hf : evaluator a)
    (hμ : ∀ i j, 0 < μ i j) (hs : ∀ i, ∑ j, μ i j = 1)
    (ht : ∀ i, ∑ j, (a i).ν j = 1) (hn : ∀ i, 1 ≤ n i)
    (hr : Readers p a r hν) :
    ∃ (out : ι → Tape) (v : ℕ), PT (resource p a μ r) (source p a μ r) out ∧
      ∀ i, Output p a μ r hν v i (out i) := by
  choose T ω δ ho hv using fun i =>
    specification (a i) (p i).canonical (μ i) (r i) (hμ i) (hs i)
  let b := query p a r T ω δ
  obtain ⟨hg,hx,hb⟩ := prepare p a μ r T ω δ he ho
  obtain ⟨v,hv'⟩ := GramLP.verified (p := b) hf hν ht (fun i => Nat.succ_le_succ (hn i))
  obtain ⟨out,h,ho'⟩ := GramLP.matrix_pt (p := b) (GramLP.bRequest b) (GramLP.bCompact b) (hr T ω δ)
  refine ⟨_,v,hg.pair (hx.comp (h.relax hb)),fun i => ?_⟩
  exact ⟨T i,ω i,δ i,out i,rfl,ho' i,fun m => (hv' m i).1,
    CutCompose.compose _ _ (hv i) (hv' 0 i).1.1⟩

theorem tapes (he : Signed.evaluator p) (hf : evaluator a)
    (hμ : ∀ i j, 0 < μ i j) (hs : ∀ i, ∑ j, μ i j = 1)
    (ht : ∀ i, ∑ j, (a i).ν j = 1) (hn : ∀ i, 1 ≤ n i)
    (hr : Readers p a r hν) :
    ∃ (q : Prog) (k v : ℕ), ∀ i,
      let w := source p a μ r i
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := time p a μ r i k
      ∃ out, Output p a μ r hν v i out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ g, tm.Halts j src (setup (g,streams out [])) ∧
          ∀ b ≤ j, ∀ c, tm.run b src = some c →
            (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨out,v,h,ho⟩ := solve p a μ r hν he hf hμ hs ht hn hr
  obtain ⟨q,k,hq⟩ := resource_tapes p a μ r h
  exact ⟨q,k,v,fun i => ⟨out i,ho i,hq i⟩⟩

end
end IntervalSums.Machine.JointLP
