/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePanel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Monotone sequence bound including an empty pivot budget -/
namespace IntervalSums.Machine.Single
open Comparison.Pivot.Band Anchor.Subdivision
open Slice.Rational

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem rowCard {a D d f s b U : ℕ} (c : Slice.Rational.Cell)
    (u : Slice.Row a D d f c.real s b U) (hc : 0 < s → 2^a ≤ s*2^b) :
    Fintype.card (Transcript.Lists c u) ≤ (2^Comparison.Pivot.walks s b)^4 := by
  have he := card_eq (Transcript.sites_eq c u)
  by_cases hs : 0 < s
  · have h : Comparison.Pivot.Scale (perfect a) (perfect a).size a b s :=
      ⟨(perfect_height _).le,(perfect_size _).trans_le (Nat.sub_le _ _),hs,hc hs⟩
    have hh := u.seek_states_le h
    simp only [Fintype.card_sigma,Flow.TreeGram.Automaton.SeekState,Fintype.card_prod,
      Fintype.card_bool,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hh
    rw [← pow_mul,Nat.mul_comm]
    unfold Transcript.Lists Slice.Rational.Guess
    rw [he]
    exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 2*2)).trans hh
  have hk : u.1.val = ∅ := Finset.card_eq_zero.mp
    (Nat.eq_zero_of_le_zero (u.1.property.trans (Nat.eq_zero_of_not_pos hs).le))
  have hz : ((perfect a).kept u.1.val).card = 0 := by
    simp [hk,Anchor.Search.Requests.kept]

  have hw : (Transcript.sites c u).card = 0 := by
    have := u.sites_bound
    omega
  unfold Transcript.Lists Slice.Rational.Guess
  rw [hw]
  refine (Fintype.card_le_of_injective
    (fun z : ListCode.Lists 0 ((perfect a).size+1) => z.val) Subtype.val_injective).trans ?_
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,pow_zero]
  exact Nat.one_le_pow _ _ (by positivity)

theorem row_bound {ι : Type} {R a D d f s b U : ι → ℕ} {c : ι → Slice.Rational.Cell}
    {u : (i : ι) → Slice.Row (a i) (D i) (d i) (f i) (c i).real (s i) (b i) (U i)}
    (hcover : ∀ i, 0 < s i → 2^a i ≤ s i * 2^b i)
    (hwalk : Bound R (fun i => 2^(Comparison.Pivot.walks (s i) (b i)))) :
    Bound R (fun i => Fintype.card (Transcript.Lists (c i) (u i))) :=
  (hwalk.pow 4).mono (fun i => rowCard _ _ (hcover i))

end IntervalSums.Machine.Single
