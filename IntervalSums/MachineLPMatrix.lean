/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPGrammar
public import IntervalSums.MachineLPBook

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Printing the signed Gram matrix on the exact turn grammar -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram (treeMatrix)
open Signed.Gram.Grammar (Nodes)
open Flow Flow.TreeGram
open TurnRead (Choice base)
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n k : ι → ℕ} {x : ι → Tape}
    {S A I Z C D : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {V : (i : ι) → Scale.Reduction (n i) (Scale.scales (p i).P) ((p i).ε:ℝ)}

variable [∀ i, Fintype (Nodes (n i) (V i).H (Scale.digits (p i).ε) (k i) (S i))] [∀ i, Fintype (Choice (p i).P (V i) (k i))]
    [∀ i, DecidableEq (Nodes (n i) (V i).H (Scale.digits (p i).ε) (k i) (S i))] [∀ i, DecidablePred (base (p i).P (V i) (k i)).root]
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    {Q : (i : ι) → Signed.Fields (C i) (D i) → Type}
    [∀ i j, Fintype (Q i j)] [∀ i j, DecidableEq (Q i j)]
    {B : (i : ι) → ∀ j, Automaton (Choice (p i).P (V i) (k i)) (Q i j)}
    {ks : (i : ι) → Input (Signed.Fields (C i) (D i))}
    {g : (i : ι) → Signed.Fields (C i) (D i) → Tape}

theorem reader_pt (h : PT R x (fun i => (p i).input))
    (hm : ∀ i, Scale.Rational.Matches ((p i).d.plan (p i).ε (p i).qs) (V i))
    (hk : PT R x (fun i => ticks (k i)))
    (hb : Machine.Bound R (fun i => 2^Signed.Gram.Input.digits (p i).ε))
    (hc : Machine.Bound R (fun i => 2^k i))
    (hks : PT R x (fun i => table (g i) (ks i).data)) (hg : ∀ i, Function.Injective (g i))
    (hf : Single.Family R x (fun i => LPPT.tuple (p i).sk (p i).ak) g B) :
    PT R x (fun i => Blocks.encode (ks i).data (Signed.Gram.row (treeMatrix (base (p i).P (V i) (k i)) (B i)))) := by
  classical
  obtain ⟨ht,hv,hr⟩ := grammar h hm hk hb hc
  have hn := (ScalarRaw.length (base_pt h)).count_bound
  have hH := (exactHeight h hm).count_bound
  let cap : ∀ i, Capacity (base (p i).P (V i) (k i)) ((n i+1)*((V i).H+2)) :=
    fun i => Capacity.ofNodes _ (by positivity) (fun _ _ h => decorated_nodes h)
  exact ReaderData.compile_pt cap ((hn.inc 1).mul (hH.inc 2)) hv hr ht
    (fun i => LPPT.tuple_inj (p i).sk_inj (p i).ak_inj) hks hg hf

end IntervalSums.Machine.GramLP
