/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPShort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Separated source and target predicates -/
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

open Upper.Uniform Upper.ShortHeader

variable {t : (i : ι) → Tag (m i)} {f : ι → ℕ} {l r v : ι → ℚ}
    {w : (i : ι) → Code (n i) (m i) (M i)} {z : (i : ι) → Stub (n i) (m i)}
variable {s : (i : ι) → SeedAt (n i) (m i)} {e : (i : ι) → Replies (n i) (m i)} {F : ι → ℕ → ℚ}

def bothScripts {n m : ℕ} (e : Replies n m) :=
  Frame.encode (Probes.script (e false)) (Probes.script (e true))

theorem both_pt {c : (i : ι) → Option (Code (n i) (m i) (M i))}
    (hn : PT R x (fun i => field (n i))) (hu : PT R x (fun i => ticks (scale (n i) (m i))))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => bothScripts (e i)))
    (h : ∀ b : Bool, PT R x (fun i => ratField (((c i).map fun w => endpoint (v i) w b).getD 0))) :
    PT R x (fun i => [accepted (s i) (e i) (v i) (c i)]) := by
  have l := Probes.check_pt hn hu hs he.left (h false)
  have r := Probes.check_pt hn hu hs he.right (h true)
  exact (l.boolAnd r).eq (fun i => by simp [accepted,Bool.forall_bool])

theorem source_pass
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (ht : PT R x (fun i => (GramLP.tags (m i)).code (t i)))
    (hv : PT R x (fun i => ratField (v i))) (hl : PT R x (fun i => ratField (l i)))
    (hr : PT R x (fun i => ratField (r i))) (hz : PT R x (fun i => (GramLP.stubs (n i) (m i)).code (z i)))
    (hu : PT R x (fun i => ticks (scale (n i) (m i))))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => bothScripts (e i))) :
    PT R x (fun i => [sourcePass (M i) (z i) (t i) (v i) (l i) (r i) (s i) (e i)]) := by
  let c := fun i => sourceCode (n i) (M i) (t i) (v i) (l i) (r i) (z i).2.1.2.val
  have hw : PT R x (fun i => short (c i)) := recover_pt hn hm hM ht hv hl hr hz.right.left.right
  have cmp := hw.left.stateEq hz (fun i => (GramLP.stubs (n i) (m i)).inj)
  exact cmp.boolAnd (both_pt (c := fun i => some (c i)) (v := v) hn hu hs he
    (fun b => endpoint_pt b hm hM hv hw))

theorem target_pass
    (hz : PT R x (fun i => (GramLP.stubs (n i) (m i)).code (z i))) (hF : Coordinates R x F) :
    Range R x (fun i l r => targetPass (z i) (F i l) (F i r)) := by
  constructor
  intro κ ix y l r hy hl hr
  have d := ((hF ix y r hy hr).subRat (hF ix y l hy hl)).ceilRat.tickClog
  have a := hy.comp (hz.right.left.pull ix)
  exact (a.left.countNat.maxNat d.countNat).decNatEq a.right.countNat

theorem empty_pt {b : ι → Bool} (h : PT R x (fun i => [b i])) (m : ι → ℕ) :
    Checked R x (fun i => Query.empty (m i) (b i)) :=
  ⟨h,fun _ _ _ _ _ => Range.fixed false,Range.fixed false⟩

theorem exact_pt
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hv : PT R x (fun i => ratField (v i)))
    (hw : PT R x (fun i => (GramLP.codes (n i) (m i) (M i)).code (w i)))
    (hF : Coordinates R x F) :
    Checked R x (fun i => Query.exactCode (F i) (v i) (some (w i))) := by
  have h := short_pt hw
  refine ⟨PT.const hv.input [false],?_,target_pass (z := fun i => recorded (w i)) h.left hF⟩
  intro κ ix y t hy ht
  constructor
  intro κ' j u l r hu hl hr
  let a := ix ∘ j
  have g := hu.comp (hy.pull j)
  have f := g.comp (h.pull a)
  have q := recover_pt (g.comp (hn.pull a)) (g.comp (hm.pull a)) (g.comp (hM.pull a))
    (hu.comp (ht.pull j)) (g.comp (hv.pull a)) (hF a u l g hl) (hF a u r g hr)
    f.left.right.left.right
  exact f.stateEq q (fun _ => short_inj)

theorem compressed_pt
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hM : PT R x (fun i => ticks (M i))) (hv : PT R x (fun i => ratField (v i)))
    (hz : PT R x (fun i => (GramLP.stubs (n i) (m i)).code (z i)))
    (hu : PT R x (fun i => ticks (scale (n i) (m i))))
    (hs : PT R x (fun i => (GramLP.seeds _ (zero_lt_one.trans (scale_gt (n i) (m i)))).code (s i)))
    (he : PT R x (fun i => bothScripts (e i))) (hF : Coordinates R x F) :
    Checked R x (fun i => Query.compressed (M i) (F i) (v i) (s i) (e i) (some (z i))) := by
  refine ⟨PT.const hv.input [false],?_,target_pass hz hF⟩
  intro κ ix y t hy ht
  constructor
  intro κ' j u l r h hl hr
  let a := ix ∘ j
  have g := h.comp (hy.pull j)
  exact source_pass (g.comp (hn.pull a)) (g.comp (hm.pull a)) (g.comp (hM.pull a))
    (h.comp (ht.pull j)) (g.comp (hv.pull a)) (hF a u l g hl) (hF a u r g hr)
    (g.comp (hz.pull a)) (g.comp (hu.pull a)) (g.comp (hs.pull a)) (g.comp (he.pull a))

end IntervalSums.Machine.Gate
