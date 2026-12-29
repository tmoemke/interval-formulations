/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPWidth
public import IntervalSums.MachineSingleFamily

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar LP tape compiler for any bounded-capacity grammar

The only size parameter used here is the maximum derivation size. The
machine infers no bound from the semantic types. All syntactic objects
are supplied by enumeration and by local algorithms for single readers.
-/
namespace IntervalSums.Machine.ReaderData
open Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {ι : Type} {R N : ι → ℕ} {x : ι → Tape}
    {S T C D : ι → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (T i)]
    {G : (i : ι) → System (S i) (T i)} [∀ i, DecidablePred (G i).root]
    {Q : (i : ι) → Signed.Fields (C i) (D i) → Type}
    [∀ i j, Fintype (Q i j)] [∀ i j, DecidableEq (Q i j)]
    {A : (i : ι) → ∀ j, Automaton (T i) (Q i j)}
    {ts : (i : ι) → Input (T i)} {ss : (i : ι) → Input (S i)}
    {qs : (i : ι) → ∀ j, Input (Q i j)}
    {ks : (i : ι) → Input (Signed.Fields (C i) (D i))}
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]

theorem matrix_pt (cap : ∀ i, Capacity (G i) (N i)) (hn : Bound R N)
    (h : PT R x (fun i => input (data (G i) (A i) (ts i) (ss i) (qs i) (ks i)))) :
    PT R x (fun i => Blocks.encode (ks i).data (Signed.Gram.row (treeMatrix (G i) (A i)))) := by
  let b := fun i => data (G i) (A i) (ts i) (ss i) (qs i) (ks i)
  let w := fun i => 8 * (size (b i) + size (b i)) * (N i + 1)
  have hw : Machine.Bound R w := ((h.output.add h.output).scale 8).mul (hn.inc 1)
  obtain ⟨p,d,hp⟩ := uniform
  apply h.comp
  refine ⟨h.output,p,_,((h.output.add hw).inc 2).pow d,fun i => ?_⟩
  apply hp (b i) (w i)
  unfold b
  rw [build_eq]
  exact Named.evaluate (G i) (A i) (ts i) (ss i) (pairOrder (qs i)) (ks i).data
    (order (ss i) (qs i) (ks i)) _ (ref_inj (ss i) (qs i) (ks i))
    (autoWidth (G i) (A i) (ts i) (ss i) (qs i) (ks i) (cap i)) (ks i).nodup

theorem compile_pt {e : (i : ι) → T i → Tape}
    {g : (i : ι) → Signed.Fields (C i) (D i) → Tape}
    (cap : ∀ i, Capacity (G i) (N i)) (hn : Machine.Bound R N)
    (hv : PT R x (fun i => table node ((ss i).data.map (toNode (G i) (ss i)))))
    (hr : PT R x (fun i => table rule ((ts i).data.map (toRule (G i) (ts i) (ss i)))))
    (ht : PT R x (fun i => table (e i) (ts i).data)) (he : ∀ i, Function.Injective (e i))
    (hk : PT R x (fun i => table (g i) (ks i).data)) (hg : ∀ i, Function.Injective (g i))
    (h : Single.Family R x e g A) :
    PT R x (fun i => Blocks.encode (ks i).data (Signed.Gram.row (treeMatrix (G i) (A i)))) := by
  obtain ⟨q,hq⟩ := Single.readers_pt h ht he hk hg
  exact matrix_pt (A := A) (ts := ts) (ss := ss) (qs := q) cap hn (hv.pair (hr.pair hq))

end IntervalSums.Machine.ReaderData
