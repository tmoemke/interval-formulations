/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPCorner
public import IntervalSums.MachineLPPosition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling a physical role and a labelled tuple -/
namespace IntervalSums.Machine.Gate
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions Words.Dimensions RankData
open TurnRead.Physical.Build.Closed

variable {b : ι → Fin 16} {d : (i : ι) → Fin (Full.cap (m i))} {C : ι → Cuts}
    {u : ι → ℕ} {a : (i : ι) → ShortHeader.Query (m i)}

variable {v : (i : ι) → Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))}
variable {j : (i : ι) → Source (m i)} {T : ι → ℕ → ℕ → ℚ}

theorem role_pt
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hc : Node R x C u)
    (hb : PT R x (fun i => Catalog.fin (b i))) (hj : PT R x (fun i => source (j i)))
    (ha : Checked R x a) :
    Ready R x (label) (fun i => Position.role (C i) (u i) (b i) (j i) (a i)) := by
  unfold source raw at hj
  apply Ready.bySum hj.right
  · intro κ ix t eq ht
    simp only [Position.role,eq]
    exact up (hn.pull ix) (hH.pull ix) (hm.pull ix) (hc.level.pull ix) (hc.left.pull ix)
      (hc.right.pull ix) (hc.split.pull ix) (hb.pull ix) (hj.left.pull ix) ht (ha.pull ix)
  · intro κ ix t eq ht
    apply Ready.bySum ht
    · intro κ' l a e he
      simp only [Position.role,eq,e]
      let g := ix ∘ l
      exact down (hn.pull g) (hH.pull g) (hm.pull g) (hc.level.pull g)
        (hc.left.pull g) (hb.pull g) (hj.left.pull g) he (ha.pull g)
    intro κ' l a e he
    simp only [Position.role,eq,e]
    let g := ix ∘ l
    exact grid (hn.pull g) (hH.pull g) (hm.pull g) (hc.level.pull g)
      (hc.left.pull g) (hb.pull g) (hj.left.pull g) he.left (ha.pull g)

theorem single_pt
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hv : PT R x (fun i => (label) i (v i)))
    (hb : PT R x (fun i => Catalog.fin (b i))) (hj : PT R x (fun i => source (j i)))
    (ha : Checked R x a) :
    Ready R x (label) (fun i => Position.single (v i) (b i) (j i) (a i)) := by
  unfold Position.single
  apply Ready.choose
  · exact (labelled hv).eq (fun i => by simp)
  · exact role_pt hn hH hm (node hv) hb hj ha
  exact Ready.fixed ha.miss.boolRat

end IntervalSums.Machine.Gate
