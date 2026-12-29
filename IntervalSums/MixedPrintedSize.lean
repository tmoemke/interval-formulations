/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedForm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Exact dimensions of the sparse service LP
Count each equality as two inequalities. Four inequalities per state
cover root nonnegativity and support, and balance. In addition to
nonnegativity for each production, two normalization inequalities and
one expected-charge inequality suffice. Coordinates can be projected
by a linear map, or written explicitly with the extra equations below.
-/
namespace IntervalSums.MixedPivot.Case
open MixedService Machine CutPaths Adaptive Adaptive.Cap CutCommonWord
noncomputable section
open Classical
set_option synthInstance.maxSize 512

def factor (g v m n B : ℕ) :=
  let w := vertices v n B
  let a := letters g n B
  actions g m n B * w * max w a ^ 3 + 4 * (nodes g m n B * w^2)

def visible (g m n : ℕ) := (n+1)*g+(n+1)+m+m

variable (C : Case) (q : ℕ) (H : C.Graph q) [Fintype C.G] [Fintype C.V]

omit [Fintype C.V] in
theorem node_size :
    Fintype.card (C.book false).deck.Node ≤
    nodes (Fintype.card C.G) (Fintype.card C.I) C.n C.B * 2^bits C.P := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  exact (Layout.state_count C.P).trans (Nat.mul_le_mul_right _ (nodes_le C.X C.B))

omit [Fintype C.V] in
theorem arc_size :
    Fintype.card (C.book false).deck.Arc ≤
    actions (Fintype.card C.G) (Fintype.card C.I) C.n C.B * 2^bits C.P := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  exact ((layout C.X C.B).rule_count C.P).trans (Nat.mul_le_mul_right _ (actions_le C.X C.B))

theorem row_size :
    Fintype.card (C.printer q H).Node ≤
      nodes (Fintype.card C.G) (Fintype.card C.I) C.n C.B * 2^bits C.P *
        vertices (Fintype.card C.V) C.n C.B ^ 2 := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  rw [card_states,card_vert]
  exact Nat.mul_le_mul_right _ C.node_size

theorem col_size :
    Fintype.card (C.printer q H).Arc ≤
      actions (Fintype.card C.G) (Fintype.card C.I) C.n C.B * 2^bits C.P *
      vertices (Fintype.card C.V) C.n C.B *
      max (vertices (Fintype.card C.V) C.n C.B) (letters (Fintype.card C.G) C.n C.B) ^ 3 := by
  apply (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
  cases isEmpty_or_nonempty (Vert C.V C.n C.B) with
  | inl h =>
    letI : IsEmpty (C.Rul q) := ⟨fun t => h.false t.2.1⟩
    change Fintype.card (C.Rul q) ≤ _
    rw [Fintype.card_eq_zero]; exact Nat.zero_le _
  | inr h =>
    have ho : OutdegreeLE (C.X.reports C.B q C.ε C.T) (Fintype.card (Letter C.G C.n C.B)) :=
      fun _ s _ => Finset.card_le_univ s
    apply (rule_card ho (short_arity _ _ _ (C.book false).deck)).trans
    rw [card_vert,card_letter]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ C.arc_size)

theorem sparse_size :
    Fintype.card (C.printer q H).Arc + 4 * Fintype.card (C.printer q H).Node + 3 ≤
    factor (Fintype.card C.G) (Fintype.card C.V) (Fintype.card C.I) C.n C.B *
      2 ^ (200 * digits C.P.C * (1 + C.P.T/C.P.C)) + 3 := by
  apply Nat.add_le_add_right
  apply (Nat.add_le_add (C.col_size q H) (Nat.mul_le_mul_left 4 (C.row_size q H))).trans
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (bits_le C.P)))
  unfold factor
  exact le_of_eq (by ring)

theorem with_coordinates :
    Fintype.card (C.printer q H).Arc + 4 * Fintype.card (C.printer q H).Node + 3 +
      2 * (Fintype.card (Exact C.G C.I C.n) + Fintype.card C.I) ≤
    factor (Fintype.card C.G) (Fintype.card C.V) (Fintype.card C.I) C.n C.B *
      2 ^ (200 * digits C.P.C * (1 + C.P.T/C.P.C)) + 3 +
      2 * visible (Fintype.card C.G) (Fintype.card C.I) C.n := by
  exact Nat.add_le_add (C.sparse_size q H)
    (by simp [Exact,PathCoord,Fintype.card_sum,Fintype.card_prod,visible])

/-- The extra constant comprises two inequalities for normalization
and the single price inequality. -/
def inequalityCount :=
  Fintype.card (C.printer q H).Arc + 4 * Fintype.card (C.printer q H).Node + 3 +
    2 * (Fintype.card (Exact C.G C.I C.n) + Fintype.card C.I)

theorem literal :
    C.inequalityCount q H ≤
    factor (Fintype.card C.G) (Fintype.card C.V) (Fintype.card C.I) C.n C.B *
      2 ^ bits C.P + 3 + 2 * visible (Fintype.card C.G) (Fintype.card C.I) C.n := by
  apply Nat.add_le_add _ (by simp [Exact,PathCoord,Fintype.card_sum,Fintype.card_prod,visible])
  apply Nat.add_le_add_right
  apply (Nat.add_le_add (C.col_size q H) (Nat.mul_le_mul_left 4 (C.row_size q H))).trans
  unfold factor
  exact le_of_eq (by ring)

end
end IntervalSums.MixedPivot.Case

namespace IntervalSums.MixedPivot.Case
open Machine Adaptive.Cap
noncomputable section

private structure Param where
  g : ℕ
  v : ℕ
  m : ℕ
  n : ℕ
  B : ℕ
  b : ℕ

private def total (x : Param) :=
  max (max x.g x.v) (max x.m x.n) + 2^x.B + 2^x.b

private theorem fixed : Bound total (fun x =>
    factor x.g x.v x.m x.n x.B * 2^x.b + 3 + 2*visible x.g x.m x.n) := by
  have b := Bound.base total
  have init := b.mono (g := fun i => max (max i.g i.v) (max i.m i.n)) (fun _ =>
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hg := init.mono (g := Param.g) (fun _ => (le_max_left _ _).trans (le_max_left _ _))
  have hv := init.mono (g := Param.v) (fun _ => (le_max_right _ _).trans (le_max_left _ _))
  have hn := init.mono (g := Param.n) (fun _ => (le_max_right _ _).trans (le_max_right _ _))
  have hm := init.mono (g := Param.m) (fun _ => (le_max_left _ _).trans (le_max_right _ _))
  have ha := b.mono (g := fun i => 2^i.B) (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hs := b.mono (g := fun i => 2^i.b) (fun _ => Nat.le_add_left _ _)
  have t := Bound.const total 2
  have k := hn.inc 1
  have u := k.mul (k.mul t)
  have z := k.mul ha
  have a := k.mul (hg.mul (z.pow 2))
  have w := (hn.inc 2).mul ((hv.mul z).mul t)
  have ma : Bound total (fun i => max (vertices i.v i.n i.B) (letters i.g i.n i.B)) :=
    (w.add a).mono (by intro i; unfold vertices letters; omega)
  have ua := u.mul a
  have p := u.add (ua.mul (hm.inc 1))
  have r := (ua.mul a).add ((ua.mul (hm.mul t)).add ua)
  have f := ((r.mul w).mul (ma.pow 3)).add ((p.mul (w.pow 2)).scale 4)
  have h := (((k.mul hg).add k).add hm).add hm
  exact ((f.mul hs).inc 3).add (h.scale 2)

theorem power : ∃ k : ℕ, ∀ (C : Case) (q : ℕ) (H : C.Graph q) [Fintype C.G] [Fintype C.V]
    (L : ℕ), Fintype.card C.G ≤ L → Fintype.card C.V ≤ L → Fintype.card C.I ≤ L → C.n ≤ L →
    C.inequalityCount q H ≤ (L + 2^C.B + 2^bits C.P + 2)^k := by
  obtain ⟨k,h⟩ := fixed
  refine ⟨k,fun C q H _ _ L hg hv hm hn => ?_⟩
  let a : Param := ⟨Fintype.card C.G,Fintype.card C.V,Fintype.card C.I,C.n,C.B,bits C.P⟩
  refine (C.literal q H).trans ((h a).trans (Nat.pow_le_pow_left ?_ _))
  simp only [total,a]
  omega

end
end IntervalSums.MixedPivot.Case
