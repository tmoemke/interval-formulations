/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalFrame
public import IntervalSums.GramPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coverage from physical header agreement

The executable plan uses only arithmetic on the proposed header. On
accepted trees passing the gate its cell is the cell of the actual
source. If the slot is absent the stored row is constant, and if no
tree passes, coverage is vacuous.
-/
namespace IntervalSums.Signed.Gram.SlotPlan
open Classical Flow.TreeGram.Automaton Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Upper.Uniform RankData

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H E k : ℕ} {S A I Z Ω : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {M m : ℕ}
    (x : Ω → Flow.Tree (Decor P X δ H E (TurnRead.rules k))) (g : Ω → Prop)
    (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar P X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)
    (hk : m ≤ k)
    (a : Placement n m 16 Ω) (w : Context n m M (ExpandedPositions.width 16 m))
    (hw : ∀ ω, g ω → skeleton (e := 16) w.1 = skeleton (a.choose M ω))

def Fits (C : Cuts) (u : ℕ) (b : Fin 16) (i : Source m) (p : SlotPlan n M i.1) :=
  p.loc = ⟨C.addressCut n b i,Cuts.levelAt u i,Cuts.addressSide b i⟩ ∧
  (∀ t, (p.coord t : ℝ) = a.coord b i t) ∧ p.seed = w.2 i.1 ∧
  ∀ z, w.1 (position b i) i.1 = some z →
    p.header = (ShortHeader.decode z (a.coord b i (a.ref b i))).physical M

include hx hr hk hw in
theorem covers_position (C : Cuts) (u : ℕ) (b : Fin 16) (i : Source m)
    (p : SlotPlan n M i.1) (hf : Fits a w C u b i p)
    (ha : Placement.Filler a w)
    (hl : ∀ ω, g ω → ∀ B, a.block ω b i = some B → C.Located (R ω) u b i B.source) :
    p.Covers g x (a.data w b i) := by
  by_cases he : w.1 (position b i) i.1 = none
  · have hh (ω : Ω) : ¬a.ready w b i ω := by simp [Placement.ready,ExpandedPositions.read,he]
    apply covers_const
    intro ω ξ _ _
    exact congrArg (fun z : Origin M Unit i.1 => z.z ()) (ha b i ω ξ (hh ω) (hh ξ))
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr he)
  have ht (ω : Ω) (hω : g ω) :
      ∃ B, a.block ω b i = some B ∧ (a.data w b i).point ω =
        B.origin (a.coord b i) (a.sep b i) (a.zero b i) w.2 := by
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr
      (mt (Placement.position_empty g a w hw b i ω hω).mpr he))
    have hp : a.data w b i = a.data (a.choose M ω,w.2) b i :=
      a.data_eq a.mode _ _ w.2 (hw ω hω) b i
    exact ⟨B,hB,by rw [hp]; exact a.present _ b i ω rfl B hB⟩
  refine p.covers_block g x _ R hx hr ((Nat.sub_le m _).trans hk) ?_
    (hf.2.2.1.trans (a.data_seed w b i).symm) ?_
  · intro ω hω
    obtain ⟨B,hB,hp⟩ := ht ω hω
    have hh : a.ready w b i ω := by
      unfold Placement.ready
      rw [read_physical _ _ (hw ω hω)]
      exact a.decoded (a.choose M ω,w.2) b i ⟨rfl,by simp [hB]⟩
    simp only [Placement.ready,ExpandedPositions.read,hz,Option.map_some,Option.some.injEq,Placement.sample,
      hB,Option.getD_some] at hh
    exact (hf.2.2.2 z hz).trans (hh.trans
      (congrArg (fun y : Origin M Unit i.1 => y.H) hp).symm)
  intro ω hω
  obtain ⟨B,hB,hp⟩ := ht ω hω
  obtain ⟨j,hj,hc,hj'⟩ := hl ω hω B hB
  unfold Captures
  rw [hf.1,funext hf.2.1]
  refine ⟨j,hj,hc,?_⟩
  rw [← show B.source = (R ω).block _ j from hj']
  exact congrArg (fun y : Origin M Unit i.1 => y.z ()) hp

variable [Fintype I] {C : Cuts} {u : ℕ}
    (node : Ω → Option (Cuts.Realized n H m u C))
    (d : Heights n I H) (hn : 0 < n)

include hx hr hk in
theorem covers_node (p : LayerPlan n m M) (b : Fin 16)
    (hf : ∀ i, Fits (Cuts.placement node d hn) w C u b i (p i))
    (ha : Placement.Filler (Cuts.placement node d hn) w)
    (hw : ∀ ω, g ω → skeleton (e := 16) w.1 =
      skeleton ((Cuts.placement node d hn).choose M ω))
    (hn' : ∀ ω, g ω → ∀ r, node ω = some r → r.X = R ω)
    (i : Source m) : (p i).Covers g x ((Cuts.placement node d hn).data w b i) := by
  apply covers_position x g R hx hr hk _ w hw C u b i (p i) (hf i) ha
  intro ω hω B hB
  change Cuts.entries node ω b i = some B at hB
  unfold Cuts.entries at hB
  cases hr : node ω with
  | none => simp [hr] at hB
  | some r =>
    rw [hr,Option.bind_some] at hB
    rw [← hn' ω hω r hr]
    exact Cuts.block_located r.cuts r.occ b i B hB

end IntervalSums.Signed.Gram.SlotPlan
