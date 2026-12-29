/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketInitial

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Continuations of a sampled band

Both proxy marks in a record have already been divided by the band
width. One parity bit per mark gives the next coarser estimate. Every
address uses its own score, query scale, and sign. Only the target
label varies with the continuation.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Target
open Classical PatternRoles
noncomputable section

variable {q l n M H k t : ℕ} {S A I Z : Type}

abbrev Curve (n M : ℕ) := {g : Fin (n+1) → Fin M // Monotone g}

def constant (n : ℕ) (h : 0 < M) : Curve n M :=
  ⟨fun _ => ⟨0,h⟩,monotone_const⟩

abbrev Record (Z : Type) (q l : ℕ) := Draw.PairMarked (Option Z) q l

def pos (P : Instance n A S I Z) (x : Record Z q l) : Fin (n+1) :=
  x.1.elim 0 (fun z => (P.addr z).cut)

def readLabel (P : Instance n A S I Z) (g : Curve n M) (x : Record Z q l) : Fin M :=
  g.val (pos P x)

theorem readLabel_mono (P : Instance n A S I Z) (g : Curve n M) (x y : Record Z q l)
    (h : pos P x ≤ pos P y) : readLabel P g x ≤ readLabel P g y := g.property h

def step (L : Levels I H) (q : ℕ) (i : I) := (2:ℝ)^(L.height i) / L.scale i / q

theorem step_nonneg (L : Levels I H) (q : ℕ) (i : I) : 0 ≤ step L q i := by
  have := L.pos i
  unfold step
  positivity

theorem step_le (L : Levels I H) (q : ℕ) (i : I) : step L q i ≤ 2 / (q:ℝ) :=
  div_le_div_of_nonneg_right ((div_le_iff₀ (L.pos i)).mpr (L.lower i)) (Nat.cast_nonneg _)

/-- A neighboring source contributes a full block of displacement.
The left and right arguments use opposite orientations. -/
def argument (L : Levels I H) (p : Pattern) (q : ℕ) (i : I) (b : Bool) (v u : ℕ) : ℝ :=
  match p.val b with
  | none => 1
  | some neighbor => clip (step L q i *
      ((if b then (u:ℝ) - v else (v:ℝ) - u) + (if neighbor then q else 0)))

theorem argument_mem (L : Levels I H) (p : Pattern) (q : ℕ) (i : I) (b : Bool) (v u : ℕ) :
    argument L p q i b v u ∈ Set.Icc (0:ℝ) 1 := by
  unfold argument
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact clip_mem _

theorem argument_dist (L : Levels I H) (p : Pattern) (q : ℕ) (i : I) (b : Bool)
    (v : ℕ) {u u' B : ℕ} (h : |(u:ℝ) - u'| ≤ B) :
    |argument L p q i b v u - argument L p q i b v u'| ≤ 2 * (B:ℝ) / q := by
  unfold argument
  cases p.val b
  · simp only [sub_self,abs_zero]; positivity
  apply (clip_dist _ _).trans
  rw [← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (step_nonneg _ _ _)]
  have he : |(if b then (u:ℝ) - v else (v:ℝ) - u) -
      (if b then (u':ℝ) - v else (v:ℝ) - u')| = |(u:ℝ) - u'| := by
    cases b <;> simp [abs_sub_comm]
  rw [he]
  exact (mul_le_mul (step_le _ _ _) h (abs_nonneg _) (by positivity)).trans_eq (by ring)

def fine (l u : ℕ) := 2^l * u
def coarse (l u : ℕ) := 2^(l+1) * (u / 2)

theorem coarsen_dist (l u : ℕ) : |(fine l u : ℝ) - coarse l u| ≤ ((2^l:ℕ) : ℝ) := by
  have h : coarse l u ≤ fine l u := by
    unfold coarse fine
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have he : fine l u ≤ coarse l u + 2^l := by
    unfold coarse fine
    rw [pow_succ,mul_assoc,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr he

variable (P : Instance n A S I Z) (L : Levels I H) (weight : Z → ℝ) (p : Pattern)

def payoff (q : ℕ) (z : Z) (v u u' : ℕ) :=
  let a := P.addr z
  a.score.eval (argument L p q a.index false v u) (argument L p q a.index true v u')

def difference (q l : ℕ) (z : Z) (v u u' : ℕ) :=
  payoff P L p q z v (fine l u) (fine l u') -
    payoff P L p q z v (coarse l u) (coarse l u')

theorem difference_bound (q l : ℕ) (z : Z) (v u u' : ℕ) :
    |difference P L p q l z v u u'| ≤ 2 * (2:ℝ)^l / q := by
  have h (b : Bool) (w : ℕ) :
      |argument L p q (P.addr z).index b v (fine l w) -
        argument L p q (P.addr z).index b v (coarse l w)| ≤ 2 * (2:ℝ)^l / q := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      argument_dist L p q (P.addr z).index b v (coarsen_dist l w)
  unfold difference payoff
  exact ((P.addr z).score.lip (argument_mem _ _ _ _ _ _ _) (argument_mem _ _ _ _ _ _ _)
    (argument_mem _ _ _ _ _ _ _) (argument_mem _ _ _ _ _ _ _)).trans (max_le (h false u) (h true u'))

def band (v : ℕ) (x : Record Z q l) :=
  PairAddress.signed weight
    (fun z => difference P L p q l z v x.2.1.val x.2.2.val) x.1

def eval (base : ℕ) (g : Curve n M) (x : Record Z q l) :=
  band P L weight p (base + (readLabel P g x).val) x

theorem eval_eq (base : ℕ) (g g' : Curve n M) (x : Record Z q l)
    (he : readLabel P g x = readLabel P g' x) :
    eval P L weight p base g x = eval P L weight p base g' x := by rw [eval,eval,he]

theorem band_bound (v : ℕ) (x : Record Z q l) :
    |band P L weight p v x| ≤ 2 * (2:ℝ)^l / q := by
  unfold band
  cases x.1 with
  | none => rw [PairAddress.signed,abs_zero]; positivity
  | some z =>
    rw [PairAddress.signed]
    split
    · rw [abs_neg]; exact difference_bound P L p q l z v _ _
    · exact difference_bound P L p q l z v _ _

theorem eval_bound (base : ℕ) (g : Curve n M) (x : Record Z q l) :
    |eval P L weight p base g x| ≤ 2 * (2:ℝ)^l / q :=
  band_bound P L weight p _ x

/-- The suffix of the target path specifies the first possible target
label. At the root this offset vanishes. -/
def offset (q t : ℕ) (u : Fin (2^k)) := u.val % 2^t * (q / 2^t)

@[simp] theorem offset_zero (q : ℕ) (u : Fin (2^k)) : offset q 0 u = 0 := by
  simp [offset,Nat.mod_one]

theorem half_size (hq : 2^(t+1) ∣ q) :
    2 * (q / 2^(t+1)) = q / 2^t := by
  have hd : 2^t ∣ q := dvd_trans (Nat.pow_dvd_pow _ (Nat.le_succ t)) hq
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t)
  rw [← mul_assoc,← pow_succ,Nat.mul_div_cancel' hq,Nat.mul_div_cancel' hd]

theorem offset_descend (hq : 2^(t+1) ∣ q) (hk : t+1 ≤ k)
    (u : Fin (2^k)) (b : Bool) :
    offset q (t+1) (Turns.descend u b) = offset q t u + b.toNat * (q / 2^(t+1)) := by
  have he : (2*u.val + b.toNat) % 2^(t+1) = 2 * (u.val % 2^t) + b.toNat := by
    let x := 2*u.val + b.toNat
    have hu : x / 2 = u.val := by cases b <;> simp [x]; omega
    have hb : x % 2 = b.toNat := by cases b <;> simp [x]
    have hv := Nat.mod_add_div (x % (2 * 2^t)) 2
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,hu,hb] at hv
    rw [pow_succ']
    exact hv.symm.trans (add_comm _ _)
  rw [offset,Turns.descend,Turns.suffix hk,he,offset,← half_size hq]
  ring

/-- Concatenation at a physical split. A pivot of zero or n+1 also
covers unary steps on a single side. -/
def join (hq : 2^(t+1) ∣ q) (pivot : ℕ) (children : Bool → Curve n (q / 2^(t+1))) :
    Curve n (q / 2^t) := by
  let f := fun i : Fin (n+1) =>
    if i.val < pivot then ((children false).val i).val
    else q / 2^(t+1) + ((children true).val i).val
  have hu (i : Fin (n+1)) : f i < q / 2^t := by
    have := ((children false).val i).isLt
    have := ((children true).val i).isLt
    rw [← half_size hq]
    unfold f
    split <;> omega
  refine ⟨fun i => ⟨f i,hu i⟩,?_⟩
  intro i j hij
  change f i ≤ f j
  have hl := (children false).property hij
  have hr := (children true).property hij
  have := ((children false).val i).isLt
  simp only [f]
  split_ifs <;> omega

theorem join_at (hq : 2^(t+1) ∣ q) (pivot : ℕ)
    (children : Bool → Curve n (q / 2^(t+1))) (a : Fin (n+1)) (b : Bool)
    (ha : if b then pivot ≤ a.val else a.val < pivot) :
    ((join hq pivot children).val a).val =
      b.toNat * (q / 2^(t+1)) + ((children b).val a).val := by
  cases b <;> simp_all [join,not_lt.mpr]

theorem eval_descend (hq : 2^(t+1) ∣ q) (hk : t+1 ≤ k) (u : Fin (2^k)) (b : Bool)
    (g : Curve n (q / 2^t)) (g' : Curve n (q / 2^(t+1))) (x : Record Z q l)
    (ha : (g.val (pos P x)).val =
      b.toNat * (q / 2^(t+1)) + (g'.val (pos P x)).val) :
    eval P L weight p (offset q t u) g x =
      eval P L weight p (offset q (t+1) (Turns.descend u b)) g' x := by
  rw [eval,eval,readLabel,readLabel,ha,offset_descend hq hk,add_assoc]

theorem eval_join (hq : 2^(t+1) ∣ q) (hk : t+1 ≤ k) (u : Fin (2^k)) (b : Bool)
    (pivot : ℕ) (children : Bool → Curve n (q / 2^(t+1))) (x : Record Z q l)
    (ha : if b then pivot ≤ (pos P x).val else (pos P x).val < pivot) :
    eval P L weight p (offset q t u) (join hq pivot children) x =
      eval P L weight p (offset q (t+1) (Turns.descend u b)) (children b) x :=
  eval_descend P L weight p hq hk u b _ _ x (join_at hq pivot children _ b ha)

/-- Telescoping the signed proxy record does not require either mark
to be active. A missing argument stays equal to one at every band. -/
theorem sum_difference {d u u' : ℕ} (z : Z) (v : ℕ) (hu : u < 2^d) (hu' : u' < 2^d) :
    (∑ l ∈ Finset.range d, difference P L p (2^d) l z v (u / 2^l) (u' / 2^l)) =
      payoff P L p (2^d) z v u u' - payoff P L p (2^d) z v 0 0 := by
  let f := fun l => payoff P L p (2^d) z v (fine l (u / 2^l)) (fine l (u' / 2^l))
  have he (l w : ℕ) : coarse l (w / 2^l) = fine (l+1) (w / 2^(l+1)) := by
    rw [coarse,fine,Nat.div_div_eq_div_mul,← pow_succ]
  have h0 : f 0 = payoff P L p (2^d) z v u u' := by simp [f,fine]
  have hd : f d = payoff P L p (2^d) z v 0 0 := by
    simp [f,fine,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hu']
  simp_rw [difference,he]
  exact (Finset.sum_range_sub' f d).trans (by rw [h0,hd])

end
end IntervalSums.Upper.NamedKey.GridFit.Target
