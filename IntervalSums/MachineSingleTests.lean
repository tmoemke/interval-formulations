/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleKeys
public import IntervalSums.MachineSingleReady

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the complete coordinate list

Two application-specific reader families remain as parameters.
The grammar determines all other coordinates and their local tests.
-/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

variable {as : (i : ι) → Input (A i)} {cs : (i : ι) → Input (C i)}
    {zs : (i : ι) → Input (Z i)} {ck : (i : ι) → C i → Tape}
    {zk : (i : ι) → Z i → Tape}

variable [∀ i, DecidableEq (A i)]
    {M : (i : ι) → C i → Test (Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i)))} {Y : (i : ι) → Z i → Test (Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i)))}
    {j : (i : ι) → Grammar.Index (C i) (A i) (Z i) (n i) (H i) (K i)}

theorem tests_pt (hH : PT R x (fun i => ticks (H i)))
    (hK : PT R x (fun i => ticks (K i))) (ha : ∀ i, Function.Injective (ak i))
    (hm : Family R x (label) ck (fun i v => (M i v).read))
    (hy : Family R x (label) zk (fun i v => (Y i v).read))
    (hj : PT R x (fun i => code (ak i) (ck i) (zk i) (j i))) :
    Ready R x (label) (fun i => Grammar.tests (k := k i) (K := K i) id (M i) (Y i) (j i)) := by
  unfold code at hj
  apply Ready.byOption hj
  · intro κ ix ej
    simp only [ej,Grammar.tests]
    exact Prepared.constant (c := fun _ => 1) (PT.const (hj.input.pull ix) _)
  · intro κ ix u ej hu
    simp only [ej]
    apply Ready.bySum hu
    · intro κ' l v eu hv
      simp only [eu]
      apply Ready.bySum hv
      · intro κ'' g c ev hc
        simp only [ev,Grammar.tests]
        exact hm.atKey (ix ∘ l ∘ g) c (PT.id hc.input) hc
      · intro κ'' g d ev hd
        simp only [ev,Grammar.tests]
        exact Prepared.shiftSlack (hH.pull (ix ∘ l ∘ g)) (hK.pull (ix ∘ l ∘ g)) hd
    · intro κ' l v eu hv
      simp only [eu]
      apply Ready.bySum hv
      · intro κ'' g d ev hd
        simp only [ev,Grammar.tests]
        exact Prepared.letter (fun i => ha (ix (l (g i)))) hd
      · intro κ'' g z ev hz
        simp only [ev,Grammar.tests]
        exact hy.atKey (ix ∘ l ∘ g) z (PT.id hz.input) hz

theorem tests_family (hn : PT R x (fun i => ticks (n i)))
    (hH : PT R x (fun i => ticks (H i))) (hK : PT R x (fun i => ticks (K i)))
    (ha : ∀ i, Function.Injective (ak i))
    (hma : PT R x (fun i => table (ak i) (as i).data))
    (hmc : PT R x (fun i => table (ck i) (cs i).data))
    (hmz : PT R x (fun i => table (zk i) (zs i).data))
    (hm : Family R x (label) ck (fun i v => (M i v).read))
    (hy : Family R x (label) zk (fun i v => (Y i v).read)) :
    Family R x (label)
      (fun i => code (n := n i) (H := H i) (K := K i) (ak i) (ck i) (zk i))
      (fun i j => (Grammar.tests (k := k i) (K := K i) id (M i) (Y i) j).read) := by
  let ix := fun z : Sigma (fun i => Grammar.Index (C i) (A i) (Z i) (n i) (H i) (K i)) => z.1
  let l := fun i => keys (n i) (H i) (K i) (as i) (cs i) (zs i)
  have kt := keys_pt hn hH hK hma hmc hmz
  have hk : Short (R ∘ ix) (fun z => code (ak (ix z)) (ck (ix z)) (zk (ix z)) z.2) :=
    (kt.output.pull ix).mono (fun z => entry_length _ ((l (ix z)).complete z.2))
  have p := PT.id (hk.pair (kt.input.pull ix))
  exact tests_pt (p.right.comp (hH.pull ix)) (p.right.comp (hK.pull ix))
    (fun z => ha (ix z)) ((hm.pull ix).comp p.right) ((hy.pull ix).comp p.right) p.left

end IntervalSums.Machine.Single
