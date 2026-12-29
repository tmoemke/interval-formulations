/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleOnline

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A left-to-right sweep and the two recursive calls at a pivot -/
namespace IntervalSums.AdaptiveScale.Sweep
open Adaptive Machine

abbrev Choice := Cell × ℕ

def run (J : Cell) (C h j : ℕ) (w : Batch) (l : List Choice) :=
  l.foldl (fun u c => u.send J C h j c.1 c.2) w

def introduced (l : List Choice) (z : ℕ) :=
  (l.map (fun c => if c.1.Has z then c.2 else 0)).sum

def after (f : Bool → Load) (l : List Choice) : Bool → Load :=
  fun d e z => f d e z + if e=d then introduced l z else 0

def new (f : Load) (l : List Choice) (d : Bool) := after (fun _ => f) l d

def legal (K : Cell) (j : ℕ) (l : List Choice) :=
  ∀ c ∈ l, c.1.Has j ∧ c.1.Sub K

variable {C h T j : ℕ} {J K : Cell} {l : List Choice} {v : View} {f : Load}

theorem run_tracks {w : Batch} {a : Bool → Load} (inv : w.Inv C h T)
    (fit : J.Fits h) (s : K.Sub J) (tr : w.Tracks J K j a) (ok : legal K j l) :
    let b := run J C h j w l
    b.Inv C h T ∧ b.Tracks J K j (after a l) ∧ b.b = w.b + introduced l j := by
  induction l generalizing w a with
  | nil =>
    have he : after a [] = a := by funext d e z; simp [after,introduced]
    simpa [run,he,introduced] using And.intro inv tr
  | cons c l ih =>
    obtain ⟨hj,hk⟩ := ok c List.mem_cons_self
    have hi := ih (Batch.send_inv inv J j c.1 c.2)
      (Batch.tracks_send inv fit s hj hk tr c.2) (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have ha : after (Batch.addLoad a c.1 c.2) l = after a (c :: l) := by
      funext d e z
      by_cases he : e = d <;> simp [after,Batch.addLoad,introduced,he,add_assoc]
    rw [ha] at hi
    refine ⟨hi.1,hi.2.1,hi.2.2.trans ?_⟩
    simp [Batch.send,introduced,hj,add_assoc]

def split (v : View) (J K : Cell) (C h j : ℕ) (l : List Choice) :=
  run J C h j (v.openAt J K j) l

/-- Only the new left endpoints affect the suffix report of the gap.
Only the new right endpoints affect the prefix report of the continuation.
All contributions from earlier pivots are passed on unchanged. -/
theorem children (g : v.Valid C h) (fit : J.Fits h) (s : K.Sub J) (hj : K.Has j)
    (pos : 0 < j) (tr : v.Tracks J K f) (ok : legal K j l) (bd : ∀ d, v.top d ≤ T)
    (cap : v.total J j + introduced l j ≤ T) :
    let b := split v J K C h j l
    b.b ≤ T ∧
    (∀ d, (b.side d).Valid C h ∧ ∀ e, (b.side d).top e ≤ T) ∧
    b.l.Tracks J (K.before j) (new f l false) ∧
    b.r.Tracks J (K.after j) (new f l true) := by
  obtain ⟨inv,hb,eq⟩ := run_tracks (Batch.opened g fit hj bd) fit s
    (Batch.open_tracks g fit tr) ok
  have ht := eq.le.trans cap
  refine ⟨ht,fun d => ⟨(inv d).1,Batch.bounds inv ht d⟩,fun e z hz => ?_,fun e z hz => ?_⟩
  · apply hb false e z
    simp only [Batch.Towards,Cell.Has,Cell.before,Bool.false_eq_true,if_false] at hj hz ⊢
    omega
  · apply hb true e z
    simp only [Batch.Towards,Cell.Has,Cell.after,if_true] at hj hz ⊢
    omega

theorem gap (f : Load) (l : List Choice) (z : ℕ) :
    new f l false true z = f true z ∧
    new f l false false z = f false z + introduced l z ∧
    new f l true true z = f true z + introduced l z ∧
    new f l true false z = f false z := by simp [new,after]

/-- The gap [4,6] after pivots 3 and 7 from the example. -/
theorem example_gap :
    let old := new (fun _ _ => 0) [(⟨2,5⟩,1),(⟨1,8⟩,1)] true
    let gap := new old [(⟨5,8⟩,2)] false
    [4,5,6].map (gap true) = [2,2,1] ∧ [4,5,6].map (gap false) = [0,2,2] := by
  decide


/-- The state cost at T ≤ 2CL is linear in L times the bit length
of C. This form allows fractional L and the integer threshold ⌊2CL⌋. -/
theorem budget_bound {L : ℝ} (hc : 0 < C) (hl : 1 ≤ L) (ht : (T:ℝ) ≤ 2*C*L) :
    (budget C T : ℝ) ≤ 213*L*digits C := by
  have hp : (0:ℝ) < C := by exact_mod_cast hc
  have hu : (1:ℝ) ≤ digits C := by exact_mod_cast (show 1 ≤ digits C from Nat.succ_pos _)
  have he : ((T/C : ℕ) : ℝ)*C ≤ T := by exact_mod_cast Nat.div_mul_le_self T C
  have hf : ((T/C : ℕ) : ℝ) ≤ 2*L := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [he,ht]
  have hw : (0:ℝ) ≤ digits C := by positivity
  have hw' : 0 ≤ L := by linarith
  have hw'' : 1 ≤ L*(digits C : ℝ) := one_le_mul_of_one_le_of_one_le hl hu
  unfold budget
  push_cast
  linarith only [hw'',hf,mul_le_mul_of_nonneg_right hl hw,mul_le_mul_of_nonneg_left hu hw',
    mul_le_mul_of_nonneg_right hf hw]

theorem inherited {L s : ℝ} (g : v.Valid C h) (tr : v.Tracks J K f)
    (bd : ∀ d, v.top d ≤ T) (hc : 0 < C) (hl : 1 ≤ L)
    (ht : (T:ℝ) ≤ 2*C*L) (hs : 0 ≤ s) (hj : K.Has j) :
    (v.code.length : ℝ) ≤ 213*L*digits C ∧
    s/L*(f true j + f false j : ℕ) ≤ 4*C*s := by
  have h₁ := ((tr true j hj).2.trans (View.read_le g J true true j)).trans (bd true)
  have h₂ := ((tr false j hj).2.trans (View.read_le g J false true j)).trans (bd false)
  have hu : ((f true j + f false j : ℕ) : ℝ) ≤ (T:ℝ)+T := by
    exact_mod_cast Nat.add_le_add h₁ h₂
  have hp : 0 < L := by linarith
  refine ⟨le_trans ?_ (budget_bound hc hl ht),?_⟩
  · exact_mod_cast View.code_bound g hc bd
  · rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hu hs,mul_le_mul_of_nonneg_left ht hs]

end IntervalSums.AdaptiveScale.Sweep
