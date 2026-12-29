/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPPiece
public import IntervalSums.MachineGramScripts
public import IntervalSums.GramLayerSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Uniform readers for exact and compressed header gates -/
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
open Upper.Uniform
variable {l : (i : ι) → Location (m i) 16}

open GridFit

theorem together {A : ι → Type} {e : (i : ι) → A i → Tape}
    {B : (i : ι) → Location (m i) 16 → Position.Piece (A i)}
    (hm : PT R x (fun i => ticks (m i))) (hb : Bound R (fun i => 2^(2^m i)))
    (body : ∀ {κ : Type} (ix : κ → ι) (y : κ → Tape) (j : (i : κ) → Location (m (ix i)) 16),
      PT (R ∘ ix) y (x ∘ ix) → PT (R ∘ ix) y (fun i => pairKey Catalog.fin Catalog.fin (j i)) →
      Ready (R ∘ ix) y (fun i => e (ix i)) (fun i => (B (ix i) (j i)).read)) :
    Ready R x e (fun i => Position.together (B i)) := by
  let js := fun i => ReaderData.prodOrder (finOrder (ExpandedPositions.width 16 (m i)))
    (finOrder (Full.cap (m i)))
  have rows : PT R x (fun i => table (pairKey Catalog.fin Catalog.fin) (js i).data) :=
    (GramLP.widths hm).finRows.depProduct (Catalog.cap_pt hm).finRows
  apply Ready.allOf (js := js) (B := fun i j => (B i j).read) rows
    (fun _ => Catalog.pair_inj Catalog.fin_inj Catalog.fin_inj) _ body
  apply (hb.pow packetConstant).mono
  intro i
  apply (Position.together_fit (B i)).2.trans
  rw [← pow_mul,Nat.mul_comm (2^m i)]
  apply Nat.pow_le_pow_right (by decide)
  have := packet_bound (m i)
  omega

variable {W : (i : ι) → FullKey (n i) (m i) (M i) 16}
    {U : (i : ι) → Skeleton (n i) (m i) 16}
    {s : (i : ι) → ShortHeader.SeedAt (n i) (m i)}
    {e : (i : ι) → GramLP.Replies (n i) (m i)}

theorem local_pt
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hv : PT R x (fun i => (label) i (v i)))
    (hW : PT R x (fun i => (GramLP.headers (n i) (m i) (M i)).code (W i)))
    (hT : Coords R x T) (hb : Bound R (fun i => 2^(2^m i))) :
    Ready R x (label) (fun i => Position.localGate (Position.ordinary (T i)) (v i) (W i)) := by
  unfold Position.localGate
  apply together hm hb
  intro κ ix y j hy hj
  exact ordinary (hy.comp (hn.pull ix)) (hy.comp (hH.pull ix)) (hy.comp (hm.pull ix))
    (hy.comp (hM.pull ix)) (hy.comp (hv.pull ix)) hj
    (header_at (hy.comp (hW.pull ix)) hj.left hj.right) (hT.move ix hy)

theorem replies_at (he : PT R x (fun i => (GramLP.replies (n i) (m i)).code (e i)))
    (hl : PT R x (fun i => pairKey Catalog.fin Catalog.fin (l i))) :
    PT R x (fun i => bothScripts (fun b => e i (l i,b))) := by
  simp only [GramLP.replies_eq,Catalog.vec] at he
  exact (he.ordPos hl.left).ordPos hl.right

theorem coded_pt
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hM : PT R x (fun i => ticks (M i)))
    (hv : PT R x (fun i => (label) i (v i)))
    (hW : PT R x (fun i => (GramLP.skeletons (n i) (m i)).code (U i)))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => (GramLP.replies (n i) (m i)).code (e i)))
    (hT : Coords R x T) (hb : Bound R (fun i => 2^(2^m i))) :
    Ready R x (label) (fun i => Position.codedGate (Position.compressed (T i) (M i)) (v i)
      (U i) (s i) (e i)) := by
  have g := GramLP.scale_pt hn.countNat hm (hb.mono (fun _ => (Nat.lt_two_pow_self).le))
  unfold Position.codedGate
  apply together hm hb
  intro κ ix y j hy hj
  exact compressed (hy.comp (hn.pull ix)) (hy.comp (hH.pull ix)) (hy.comp (hm.pull ix))
    (hy.comp (hM.pull ix)) (hy.comp (hv.pull ix)) hj
    (skeleton_at (hy.comp (hW.pull ix)) hj.left hj.right)
    (hy.comp (g.pull ix)) (hy.comp (hs.pull ix)) (replies_at (hy.comp (he.pull ix)) hj)
    (hT.move ix hy)

end IntervalSums.Machine.Gate
