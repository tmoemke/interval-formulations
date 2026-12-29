/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MixedService

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local two-sided reports in Theorem 17
-/

namespace IntervalSums.MixedService
open CutGraph CutPaths CutLocal CutParameters CutCounters Service MixedTransfer
noncomputable section

variable {V G I : Type} {n B : ℕ} (X : Input V G I n)

theorem hit_iff (e : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    prefixCount e a < prefixCount e b ↔ ∃ j, a < j ∧ j ≤ b ∧ e j = true := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases h' : a ≤ b
    · have hstep := prefixCount_mono e h'
      have hlast : (∃ j, a < j ∧ j ≤ b+1 ∧ e j = true) ↔
          (∃ j, a < j ∧ j ≤ b ∧ e j = true) ∨ e (b+1) = true := by
        constructor
        · rintro ⟨j,hj,hb,he⟩
          by_cases h : j = b+1
          · exact Or.inr (h ▸ he)
          exact Or.inl ⟨j,hj,by omega,he⟩
        · rintro (⟨j,hj,hb,he⟩|he)
          · exact ⟨j,hj,by omega,he⟩
          exact ⟨b+1,by omega,le_rfl,he⟩
      rw [hlast, ← ih h', prefixCount]
      cases e (b+1) <;> simp
      omega
    · rw [show a = b+1 by omega]
      simp only [lt_self_iff_false, false_iff, not_exists]
      intro j
      omega

theorem Input.hits_iff (y : X.Path) (i : I) :
    0 < X.hits y i ↔ ∃ j : Fin (n+1), X.a i < j.val ∧ j.val ≤ X.b i ∧
        X.opening (y.val j) = true := by
  rw [hits, Nat.sub_pos_iff_lt, pref, hit_iff _ (X.hab i).le]
  constructor
  · rintro ⟨j,ha,hb,ho⟩
    have hj := hb.trans (X.hbn i)
    exact ⟨⟨j,Nat.lt_succ_of_le hj⟩,ha,hb,by simpa [event,hj] using ho⟩
  · rintro ⟨j,ha,hb,ho⟩
    exact ⟨j.val,ha,hb,by simpa [event,Nat.le_of_lt_succ j.isLt] using ho⟩

/-- This use of the path construction requires no predetermined score
addresses. Instead the interval recursion selects them. -/
def Input.data : Data X.Path Unit I Empty Unit n where
  query := Empty.elim
  cut := Empty.elim
  a := X.a
  b := X.b
  scale _ := X.scale
  g := id
  R y _ := X.pref y
  arc _ := Empty.elim
  score := Empty.elim
  hab i := (X.hab i).le
  hbn := X.hbn
  hj d := d.elim
  hs _ := X.hs
  hg := strictMono_id
  hg0 := rfl
  mono y _ := prefixCount_mono (X.event y)
  zero _ _ := rfl
  size y _ j _ := by
    simp only [pref, prefixCount, id_eq]
    cases X.event y (j+1) <;> simp
  lip d := d.elim

abbrev Input.machine (ε : ℝ) := X.data.build (ε/2)

def Input.base (ε : ℝ) : Base (X.machine ε) V G where
  graph := X.graph
  arc y := y.val
  legal z := ⟨fun h => ⟨⟨z,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  inc _ e _ := (X.opening e).toNat
  step y _ j := by
    change X.pref y (j.val+1) = X.pref y j.val + (X.opening (y.val j.succ)).toNat
    simp only [pref, prefixCount]
    rw [event, dif_pos (show j.val+1 ≤ n from j.isLt)]
    rfl

abbrev Letter (G : Type) (n B : ℕ) := Fin (n+1) × Edge G Unit n B

def Input.letters (ε : ℝ) (x : Expanded X.Path Unit n B) (j : Fin (n+1)) :
    Letter G n B :=
  (j,transition (X.machine ε) (X.base ε).arc x j)

def Input.report (ε : ℝ) (T : Tables Unit I) (i : I) (e : Letter G n B) : ℝ :=
  let p := entry T e.1.val e.2.2.2 ()
  let readCount (k : ℕ) := clip (((2^(level n (X.scale i) - resolution (ε/2)) * k : ℕ) : ℝ) /
    X.scale i)
  X.f i (clip (readCount (p.1 i) + readCount (p.2 i)))

theorem clip_pair {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    clip (x+y) = clip (clip x + clip y) := by
  by_cases hx1 : 1 ≤ x
  · rw [clip_eq_one (by linarith : 1 ≤ x + y), clip_eq_one hx1,
      clip_eq_one (le_add_of_nonneg_right (clip_mem y).1)]
  by_cases hy1 : 1 ≤ y
  · rw [clip_eq_one (by linarith : 1 ≤ x + y), clip_eq_one hy1,
      clip_eq_one (le_add_of_nonneg_left (clip_mem x).1)]
  have he : clip x = x := by simp [clip, max_eq_right hx, min_eq_right (not_le.mp hx1).le]
  have hf : clip y = y := by simp [clip, max_eq_right hy, min_eq_right (not_le.mp hy1).le]
  rw [he,hf]

theorem Input.split (y : X.Path) (i : I) (j : ℕ) (ha : X.a i ≤ j) (hb : j ≤ X.b i) :
    X.gain y i = X.f i (clip
      (clip (((X.pref y j - X.pref y (X.a i) : ℕ) : ℝ) / X.scale i) +
       clip (((X.pref y (X.b i) - X.pref y j : ℕ) : ℝ) / X.scale i))) := by
  have ha' : X.pref y (X.a i) ≤ X.pref y j := prefixCount_mono _ ha
  have hb' : X.pref y j ≤ X.pref y (X.b i) := prefixCount_mono _ hb
  have he : X.hits y i = (X.pref y j - X.pref y (X.a i)) +
      (X.pref y (X.b i) - X.pref y j) := by unfold hits; omega
  have hs := X.hs i
  rw [gain,he,Nat.cast_add,add_div,clip_pair (by positivity) (by positivity)]

theorem Input.report_error {ε : ℝ} (hε : 0 < ε) (T : Tables Unit I)
    (x : Expanded X.Path Unit n B) (i : I) (j : Fin (n+1))
    (ha : X.a i < j.val) (hb : j.val ≤ X.b i) :
    |X.gain x.1 i - X.report ε T i (X.letters ε x j)| ≤
      if (X.machine ε).bad T x i = 0 then ε/4 else 1 := by
  split
  next hz =>
    let M := X.machine ε
    have hz' : CutRead.bad M.lev (resolution (ε/2)) M.a M.b
        (M.R ∘ Prod.fst) (read T ∘ Prod.snd) x i = 0 := hz
    have h := CutVector.dyadic_coordinate_error (M.mono x.1 ())
      (fun t => (read T x.2 () t).1 i) (fun t => (read T x.2 () t).2 i)
      (M.hs () i) (M.small () i) (M.large x.1 () i)
      (CutRead.zero_each hz' ()) (show M.a i ≤ j.val from ha.le) hb
    rw [X.split _ _ _ ha.le hb]
    apply (X.lip _ _ _ (clip_mem _) (clip_mem _)).trans
    apply (clip_dist _ _).trans
    rw [add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add h.1 h.2).trans
    have := resolution_error (show 0 < ε/2 by positivity)
    linarith
  next =>
    have h : X.gain x.1 i ∈ Set.Icc (0 : ℝ) 1 := X.range _ _ (clip_mem _)
    have h' : X.report ε T i (X.letters ε x j) ∈ Set.Icc (0 : ℝ) 1 :=
      X.range _ _ (clip_mem _)
    apply abs_le.mpr
    constructor <;> linarith [h.1,h.2,h'.1,h'.2]


end
end IntervalSums.MixedService
