/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMatrix
public import IntervalSums.MachineSingleTests

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the two families of application-specific readers

Only the auxiliary tests and the reported scores vary with the LP
construction. The compiler builds the normalization, shift and letter
tests and all product automata, and prints the common signed system.
-/
namespace IntervalSums.Machine.GramLP
open Signed.Gram (Test treeMatrix)
open Signed.Gram.Grammar (Nodes tests)
open TurnRead (Choice base)
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {V : (i : ι) → Scale.Reduction (n i) (Scale.scales (p i).P) ((p i).ε:ℝ)}
    [∀ i, Fintype (Nodes (n i) (V i).H (Scale.digits (p i).ε) (k i) (S i))]
    [∀ i, Fintype (Choice (p i).P (V i) (k i))]
    [∀ i, DecidableEq (Nodes (n i) (V i).H (Scale.digits (p i).ε) (k i) (S i))]
    [∀ i, DecidablePred (base (p i).P (V i) (k i)).root]
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (Z i)]
    {M : (i : ι) → C i → Test (Choice (p i).P (V i) (k i))}
    {Y : (i : ι) → Z i → Test (Choice (p i).P (V i) (k i))}
    {cs : (i : ι) → Input (C i)} {zs : (i : ι) → Input (Z i)}
    {ck : (i : ι) → C i → Tape} {zk : (i : ι) → Z i → Tape}

theorem compile_pt (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i))
    (hk : PT R x (fun i => ticks (k i))) (hK : PT R x (fun i => ticks (K i)))
    (hb : Bound R (fun i => 2^Signed.Gram.Input.digits (p i).ε))
    (hc : Bound R (fun i => 2^k i))
    (hs : ∀ i, Function.Injective (ck i)) (hcs : PT R x (fun i => table (ck i) (cs i).data))
    (hz : ∀ i, Function.Injective (zk i)) (hzs : PT R x (fun i => table (zk i) (zs i).data))
    (hM : Single.Family R x (fun i => LPPT.tuple (p i).sk (p i).ak) ck (fun i j => (M i j).read))
    (hY : Single.Family R x (fun i => LPPT.tuple (p i).sk (p i).ak) zk (fun i j => (Y i j).read)) :
    PT R x (fun i => Blocks.encode (Single.keys (n i) (V i).H (K i) (p i).aa (cs i) (zs i)).data
      (Signed.Gram.row (treeMatrix (base (p i).P (V i) (k i))
        (fun j => (tests (k := k i) (K := K i) id (M i) (Y i) j).read)))) := by
  have hn := ScalarRaw.length (base_pt h)
  have hH := exactHeight h hm
  have ha := ScalarRaw.letters (base_pt h)
  have ht := Single.keys_pt hn hH hK ha hcs hzs
  have hf := Single.tests_family (M := M) (Y := Y)
    hn hH hK (fun i => (p i).ak_inj) ha hcs hzs hM hY
  exact reader_pt h hm hk hb hc ht (fun i => Single.code_inj (p i).ak_inj (hs i) (hz i)) hf

end IntervalSums.Machine.GramLP
