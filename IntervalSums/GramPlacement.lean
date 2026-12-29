/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSeekBatch
public import IntervalSums.GramLocation
public import IntervalSums.GramStorage
public import IntervalSums.UniformPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading the physical fields at a fixed ordinary tuple

For a fixed encoded context the same positions are enabled for every
sample passing the header test. The cut geometry determines where to
read each enabled position. Disabled positions use a constant filler.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
open Classical Decorated GridFit RankData Uniform
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m M n H E k : ℕ} {Ω S A I Z : Type}
    {Y : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}
    (x : Ω → Flow.Tree (Flow.TreeGram.Automaton.Decor Y X δ H E (TurnRead.rules k)))
    (g : Ω → Prop) (R : Ω → RankData n H)
    (hx : ∀ ω, g ω → (grammar Y X δ H E (TurnRead.rules k)).Accepted (x ω))
    (hr : ∀ ω, g ω → ∀ i, TurnRead.rank (x ω) i = (R ω).r i)
    (hk : m ≤ k)

def Filler (p : Placement n m 16 Ω) (w : Context n m M (width 16 m)) :=
  ∀ b i ω ω', ¬p.ready w b i ω → ¬p.ready w b i ω' →
    (p.data w b i).point ω = (p.data w b i).point ω'

theorem filler (p : Placement n m 16 Ω) (w : Context n m M (width 16 m)) :
    Filler p w :=
  fun b i => (p.exists_origin w b i).choose_spec.2.2

variable (p : Placement n m 16 Ω) (w : Context n m M (width 16 m))
    (hf : Filler p w) (hw : ∀ ω, g ω → skeleton (e := 16) w.1 = skeleton (p.choose M ω))

include hw in
theorem position_empty (b : Fin 16) (i : Source m) (ω : Ω) (hω : g ω) :
    w.1 (position b i) i.1 = none ↔ p.block ω b i = none := by
  have he := same_entry _ _ (hw ω hω) (position b i) i.1
  rw [← Option.map_eq_none_iff (f := stub),he,Option.map_eq_none_iff,choose,EndpointMode.encode_empty,pack_empty,entry,Option.map_eq_none_iff]

include hf in
theorem empty_readable (b : Fin 16) (i : Source m) (he : w.1 (position b i) i.1 = none) :
    Origin.Readable x g (p.data w b i) := by
  have hh (ω : Ω) : ¬p.ready w b i ω := by simp [ready,read,he]
  apply Origin.readable_constant
  intro ω ω' _ _
  exact congrArg (fun a : Origin M Unit i.1 => a.z ()) (hf b i ω ω' (hh ω) (hh ω'))

include hf hw hx hr hk in
theorem located_readable (C : Cuts) (u : ℕ) (b : Fin 16) (i : Source m)
    (hl : ∀ ω, g ω → ∀ B, p.block ω b i = some B → C.Located (R ω) u b i B.source) :
    Origin.Readable x g (p.data w b i) := by
  by_cases he : w.1 (position b i) i.1 = none
  · exact empty_readable x g p w hf b i he
  let h := Cuts.levelAt u i
  let t := C.addressCut n b i
  have ha (ω : Ω) (hω : g ω) :
      ∃ j, j ∈ (R ω).occupied h ∧ Cuts.Nearby (Cuts.addressSide b i) ((R ω).index h t) j ∧
        (p.data w b i).z ω =
          Anchor.Subdivision.coords ((R ω).block h j) (m-i.1.val/2) (p.coord b i) := by
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr
      (mt (position_empty g p w hw b i ω hω).mpr he))
    obtain ⟨j,hj,hc,heq⟩ := hl ω hω B hB
    refine ⟨j,hj,hc,?_⟩
    rw [← show B.source = (R ω).block h j from heq]
    have hp : p.data w b i = p.data (p.choose M ω,w.2) b i :=
      p.data_eq p.mode _ _ w.2 (hw ω hω) b i
    rw [hp]
    exact congrArg (fun a : Origin M Unit i.1 => a.z ())
      (p.present _ b i ω rfl B hB)
  have hk' : m-i.1.val/2 ≤ k := (Nat.sub_le _ _).trans hk
  cases hs : Cuts.addressSide b i with
  | none =>
    apply Origin.readable_block _ x g R hx hr (p.coord b i) t h 0 0 (by simpa using hk')
    intro ω hω
    obtain ⟨j,hj,hc,hz⟩ := ha ω hω
    rw [hs] at hc
    exact ⟨j,hj,by simpa using (show j = _ from hc),by simp [Nat.mod_one],hz⟩
  | some right =>
    apply Origin.readable_neighbor _ x g R hx hr (p.coord b i) t h right hk'
    intro ω hω
    obtain ⟨j,hj,hc,hz⟩ := ha ω hω
    rw [hs] at hc
    exact ⟨j,hj,hc,hz⟩

variable [Fintype I] {C : Cuts} {u : ℕ}
    (node : Ω → Option (Cuts.Realized n H m u C))
    (d : Heights n I H) (hn : 0 < n)

include hx hr hk in
theorem data_stub_readable
    (hf : Filler (Cuts.placement node d hn) w)
    (hw : ∀ ω, g ω → skeleton (e := 16) w.1 =
      skeleton ((Cuts.placement node d hn).choose M ω))
    (hn' : ∀ ω, g ω → ∀ r, node ω = some r → r.X = R ω)
    (b : Fin 16) (i : Source m) :
    Origin.Readable x g ((Cuts.placement node d hn).data w b i) := by
  apply located_readable x g R hx hr hk _ w hf hw C u b i
  intro ω hω B hB
  change Cuts.entries node ω b i = some B at hB
  unfold Cuts.entries at hB
  cases hr : node ω with
  | none => simp [hr] at hB
  | some r =>
    rw [hr,Option.bind_some] at hB
    rw [← hn' ω hω r hr]
    exact Cuts.block_located r.cuts r.occ b i B hB

include hx hr hk in
theorem data_readable
    (hf : Filler (Cuts.placement node d hn) w)
    (hw : ∀ ω, g ω → w.1 = (Cuts.placement node d hn).choose M ω)
    (hn' : ∀ ω, g ω → ∀ r, node ω = some r → r.X = R ω)
    (b : Fin 16) (i : Source m) :
    Origin.Readable x g ((Cuts.placement node d hn).data w b i) :=
  data_stub_readable x g R hx hr hk w node d hn hf (fun ω hω => by rw [hw ω hω]) hn' b i

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Placement
