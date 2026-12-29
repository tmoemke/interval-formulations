/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketBudgetDefs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Remaining charges of a role

The potential at depth t pays for all shortenings from t through
the penultimate depth. The dependence on mass is additive, so even
at a split one budget suffices for both descendant lists.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Budget
open Classical Finset GridFit GridFit.Lengths
noncomputable section

private theorem sum_inj_le {A B : Type} [Fintype A] [Fintype B] (i : A ↪ B)
    (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (i a)) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, f a ≤ ∑ b, g b := by
  calc
    _ = ∑ b ∈ univ.map i, g b := by simp only [sum_map,h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hg _

theorem charge_pos (q t l : ℕ) {W : ℝ} (hw : 0 ≤ W) : 0 ≤ charge q t l W := by
  rw [charge_eq]
  exact mul_nonneg (mul_nonneg (by positivity) (Lengths.decay_nonneg _)) (Lengths.decay_nonneg _)

def remaining (d t l : ℕ) (W : ℝ) :=
  ∑ i ∈ Ico t d, charge (2^d) i l W

theorem rem_add (d t l : ℕ) (W U : ℝ) :
    remaining d t l (W+U) = remaining d t l W + remaining d t l U := by
  unfold remaining
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [charge_eq]; ring

theorem rem_nonneg (d t l : ℕ) {W : ℝ} (hw : 0 ≤ W) : 0 ≤ remaining d t l W :=
  sum_nonneg fun _ _ => charge_pos _ _ _ hw

theorem rem_zero (d t l : ℕ) : remaining d t l 0 = 0 := by
  simp [remaining,charge_eq]

theorem rem_step (d t l : ℕ) (W : ℝ) :
    (if t < d then charge (2^d) t l W else 0) + remaining d (t+1) l W =
      remaining d t l W := by
  unfold remaining
  split
  · rename_i h
    exact (sum_eq_sum_Ico_succ_bot h (fun i => charge (2^d) i l W)).symm
  · rename_i h
    rw [Ico_eq_empty_of_le (by omega : d ≤ t + 1),Ico_eq_empty_of_le (by omega : d ≤ t)]
    simp

variable {m : ℕ} (k : Distance m) (h : ℕ) (f : Role m → ℝ)

def fee (r : Reserved k h) :=
  let c := charge (q k h r.val) r.val.1.val r.val.2.2.val (f r.val)
  (if r.val.1.val = 0 then c else 0) +
    (if r.val.1.val < common k h r.val then c else 0)

def later (r : Reserved k h) :=
  remaining (common k h r.val) (r.val.1.val + 1) r.val.2.2.val (f r.val)

def inherited (r : Reserved k h) :=
  if 0 < r.val.1.val then remaining (common k h r.val) r.val.1.val r.val.2.2.val (f r.val)
  else 0

def newCost (r : Reserved k h) :=
  if r.val.1.val = 0 then
    charge (q k h r.val) 0 r.val.2.2.val (f r.val) +
      remaining (common k h r.val) 0 r.val.2.2.val (f r.val)
  else 0

def incoming := ∑ r : Reserved k h, inherited k h f r
def outgoing := ∑ r : Reserved k h, later k h f r

theorem step (r : Reserved k h) :
    fee k h f r + later k h f r = newCost k h f r + inherited k h f r := by
  unfold fee later newCost inherited
  dsimp only [q]
  rw [add_assoc,rem_step]
  by_cases hz : r.val.1.val = 0
  · simp [hz]
  · simp only [if_neg hz, if_pos (Nat.pos_of_ne_zero hz)]

theorem outgoing_pos (hf : ∀ r, 0 ≤ f r) : 0 ≤ outgoing k h f :=
  sum_nonneg fun _ _ => rem_nonneg _ _ _ (hf _)

theorem outgoing_add (f₁ f₂ : Role m → ℝ) (he : ∀ r : Reserved k h,
    f r.val = f₁ r.val + f₂ r.val) :
    outgoing k h f = outgoing k h f₁ + outgoing k h f₂ := by
  unfold outgoing later
  rw [← sum_add_distrib]
  exact sum_congr rfl fun r _ => by rw [he r, rem_add]

theorem incoming_zero (hz : ∀ r : Reserved k h, 0 < r.val.1.val → f r.val = 0) :
    incoming k h f = 0 := by
  apply sum_eq_zero
  intro r _
  unfold inherited
  split
  · rename_i hr
    rw [hz r hr,rem_zero]
  · rfl

theorem transfer {k' : Distance m} {h' : ℕ} (g : Role m → ℝ)
    (hg : ∀ r, 0 ≤ g r) (ha : Agrees k k' h) (he : h' = h+1)
    (hm : ∀ j : ReservedIncoming k h, f j.val.val = g (parent j.val)) :
    incoming k h f ≤ outgoing k' h' g := by
  let i := reservedChild ha he
  let a := fun j : ReservedIncoming k h =>
    remaining (common k h j.val.val) j.val.val.1.val j.val.val.2.2.val (f j.val.val)
  have hc : incoming k h f = ∑ j : ReservedIncoming k h, a j := by
    let u := reservedSource k h
    calc
      _ = ∑ r ∈ univ.map u, inherited k h f r := by
        symm
        apply sum_subset (subset_univ _)
        intro r _ hr
        unfold inherited
        exact if_neg fun hp => hr (mem_map.mpr ⟨⟨⟨r.val,hp⟩,r.property⟩,mem_univ _,rfl⟩)
      _ = _ := by
        rw [sum_map]
        exact sum_congr rfl fun j _ => if_pos j.val.property
  rw [hc]
  refine sum_inj_le i a (later k' h' g) ?_ (fun _ => rem_nonneg _ _ _ (hg _))
  intro j
  change _ = remaining (common k' h' (parent j.val)) ((parent j.val).1.val + 1)
    j.val.val.2.2.val (g (parent j.val))
  dsimp only [a]
  rw [depth,he,common_parent ha,hm]

def allowance (p : Pattern) :=
  let d := common k h (0,p,0)
  if 0 < d then 288 * f (0,p,0) / (↑(2 ^ d : ℕ) : ℝ) else 0

def bandCost (d : ℕ) (W : ℝ) (l : ℕ) :=
  if 0 < d then charge (2^d) 0 l W + remaining d 0 l W else 0

theorem band_nonneg (d : ℕ) {W : ℝ} (hw : 0 ≤ W) (l : ℕ) :
    0 ≤ bandCost d W l := by
  unfold bandCost
  split
  · exact add_nonneg (charge_pos _ _ _ hw) (rem_nonneg _ _ _ hw)
  · exact le_rfl

theorem sum_bands (p : Pattern) (hf : ∀ r, 0 ≤ f r) :
    ∑ l : Fin (m+1), bandCost (common k h (0,p,0)) (f (0,p,0)) l.val ≤
      allowance k h f p := by
  rw [Fin.sum_univ_eq_sum_range]
  unfold bandCost allowance
  by_cases hp : 0 < common k h (0,p,0)
  · simp only [if_pos hp,remaining,Nat.Ico_zero_eq_range]
    exact sum_charge _ _ _ (hf _)
  · simp [hp]

private abbrev Start := {r : Reserved k h // r.val.1.val = 0}

private def index : Start k h ↪ Pattern × Fin (m+1) :=
  ⟨fun r => r.val.val.2, fun r s e =>
    Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (r.property.trans s.property.symm)) e))⟩

theorem sum_new (hf : ∀ r, 0 ≤ f r) (hb : ∀ (p : Pattern) l, f (0,p,l) = f (0,p,0)) :
    ∑ r : Reserved k h, newCost k h f r ≤ ∑ p, allowance k h f p := by
  let z := fun a : Pattern × Fin (m+1) =>
    bandCost (common k h (0,a.1,0)) (f (0,a.1,0)) a.2.val
  calc
    _ = ∑ r : Start k h, newCost k h f r.val := by
      rw [← sum_subtype (univ.filter fun r : Reserved k h => r.val.1.val = 0)
        (by simp : ∀ r, r ∈ _ ↔ r.val.1.val = 0)]
      symm
      exact sum_subset (filter_subset _ _) fun r hr hn =>
        if_neg fun hp => hn (mem_filter.mpr ⟨hr,hp⟩)
    _ ≤ ∑ a, z a := by
      refine sum_inj_le (index k h) _ _ ?_ (fun _ => band_nonneg _ (hf _) _)
      rintro ⟨⟨⟨t,p,l⟩,hr⟩,ht⟩
      change t.val = 0 at ht
      have he : t = 0 := Fin.ext ht
      subst t
      have hp : 0 < common k h (0,p,0) := (Nat.zero_le _).trans_lt hr.2
      change (if (0:ℕ) = 0 then charge (2^common k h (0,p,0)) 0 l.val (f (0,p,l)) +
        remaining (common k h (0,p,0)) 0 l.val (f (0,p,l)) else 0) =
          bandCost (common k h (0,p,0)) (f (0,p,0)) l.val
      rw [hb p l,if_pos rfl,bandCost,if_pos hp]
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun p _ => sum_bands k h f p hf

theorem balance (hf : ∀ r, 0 ≤ f r) (hb : ∀ (p : Pattern) l, f (0,p,l) = f (0,p,0)) :
    (∑ r : Reserved k h, fee k h f r) + outgoing k h f ≤
      (∑ p, allowance k h f p) + incoming k h f := by
  unfold outgoing incoming
  rw [← sum_add_distrib]
  simp only [step,sum_add_distrib]
  exact add_le_add_left (sum_new k h f hf hb) _

end
end IntervalSums.Upper.NamedKey.PatternRoles.Budget
