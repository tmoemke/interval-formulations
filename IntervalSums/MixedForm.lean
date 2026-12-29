/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedPrint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The LP on precisely the printed rows and columns
All names of states and rules are injective. The same sparse balance
system is used for every coordinate. The extra scalar is the right hand
side of the expected-charge inequality.
-/
namespace IntervalSums.MixedTransfer
open CutCommonWord CutCommonWord.Grammar Adaptive.Cap
noncomputable section

variable {S T A D I Y : Type} {Γ : Grammar S T A} (F : Listing Γ)
    {P : Problem Y D I} {O : Output T D I} {μ : I → ℝ} {ε : ℝ} {q : ℕ}

def restricted (O : Output T D I) : Output F.Arc D I where
  exact d t := O.exact d t.val
  reward i t := O.reward i t.val
  price t := O.price t.val

theorem restrict_reads [Fintype I] {ts : List F.Arc} {ws : List A} {y : Y} {e : I → ℕ} :
    Reads P (restricted F O) μ ε q (ts,ws) y e ↔
      Reads P O μ ε q (ts.map Subtype.val,ws) y e := by
  have he (f : T → ℝ) : total (f ∘ Subtype.val) (ts,ws) = total f (ts.map Subtype.val,ws) := by
    simp [total]
  constructor
  · intro h
    exact ⟨fun d => (he _).symm.trans (h.exact d), (he _).symm.trans h.price,
      fun i => by rw [Output.estimate,← he]; exact h.err i,h.passes⟩
  · intro h
    exact ⟨fun d => (he _).trans (h.exact d), (he _).trans h.price,
      fun i => by
        change |P.reward y i - total (O.reward i ∘ Subtype.val) (ts,ws)| ≤ _
        rw [he]; exact h.err i,h.passes⟩

theorem Realizes.listing [Fintype I] (h : Realizes P O Γ μ ε q) :
    Realizes P (restricted F O) F.grammar μ ε q := by
  constructor
  · rintro ⟨ts,ws⟩ hd
    obtain ⟨y,e,hy,hr⟩ := h.sound (ts.map Subtype.val,ws) (F.equivalent.mpr ⟨_,hd,rfl⟩)
    exact ⟨y,e,hy,(restrict_reads F).mpr hr⟩
  · intro y hy
    obtain ⟨⟨ts,ws⟩,e,hd,hr,hb⟩ := h.complete y hy
    obtain ⟨us,hu,rfl⟩ := F.equivalent.mp hd
    exact ⟨(us,ws),e,hu,(restrict_reads F).mpr hr,by
      simpa only [total,List.map_map] using! hb⟩

end
end IntervalSums.MixedTransfer

namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord MixedTransfer
noncomputable section
open Classical

variable (C : Case) (q : ℕ) (H : C.Graph q) (b : ℚ)

def form := Frame.encode (ratField b) ((C.book false).productTape H)

def polytope :=
  projected (restricted (C.printer q H) (C.coeff q)) (C.printer q H).grammar b

theorem printed (hn : 0 < C.n) (hu : C.P.u = C.X.u) (hε : 0 < C.ε)
    (ht : C.X.Good C.B q C.ε C.μ C.T) :
    Realizes (C.X.problem (C.P.C*C.P.h))
      (restricted (C.printer q H) (C.coeff q)) (C.printer q H).grammar C.μ C.ε q :=
  (C.coeff_realizes q hn hu hε ht).listing _

theorem formulation [Fintype C.G] [Nonempty C.I] (hu : C.P.u = C.X.u) (hε : 0 < C.ε)
    (ht : C.X.Good C.B q C.ε C.μ C.T) (hb : (b : ℝ) = MixedTransfer.budget C.ε q)
    (hμ : ∀ i, 0 < C.μ i) (hs : ∑ i, C.μ i = 1) {p : Mixed.Exponent}
    (hp : admissible p q) :
    let Y := C.X.problem (C.P.C * C.P.h)
    let R := C.polytope q H b
    Mixed.Covers id C.μ p C.ε (Y.hull Y.inner) R ∧
    Mixed.Covers id C.μ p C.ε R (Y.hull Y.outer) := by
  unfold polytope
  rw [hb]
  exact (C.printed q H C.X.positive hu hε ht).formulation hμ hs hε.le hp

theorem original [Fintype C.G] [Nonempty C.I] (hu : C.P.u = C.X.u) (hε : 0 < C.ε)
    (ht : C.X.Good C.B q C.ε C.μ C.T) (hb : (b : ℝ) = MixedTransfer.budget C.ε q)
    (hμ : ∀ i, 0 < C.μ i) (hs : ∑ i, C.μ i = 1) {p : Mixed.Exponent}
    (hp : admissible p q) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hd : ∀ j, 1 ≤ j → j ≤ C.n → ((C.P.C*C.P.h : ℕ) : ℝ) ≤ η * C.X.u j) :
    let Y := C.X.problem (C.P.C * C.P.h)
    let R := C.polytope q H b
    (retain η '' Y.hull Y.outer ⊆ Y.hull Y.inner) ∧
    Mixed.Covers id C.μ p C.ε (Y.hull Y.inner) R ∧
    Mixed.Covers id C.μ p C.ε R (Y.hull Y.outer) :=
  ⟨C.X.thin_hull hη hη' hd,C.formulation q H b hu hε ht hb hμ hs hp⟩

end
end IntervalSums.MixedPivot.Case
