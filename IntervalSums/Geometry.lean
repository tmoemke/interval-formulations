/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Blocks
public import IntervalSums.PatternIndex
public import IntervalSums.Slot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common set of patterns for all addresses

Fix the ranks. The location of every meeting and its lists of marks depend
only on the ranks, the query height and the distance. A slot identifies the
correction and the indices of its participating blocks. We use the center
block again on the unused side of a one-sided correction.
-/
namespace IntervalSums.Geometry
open Rounding Finset
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H)

structure Label where
  a : ℕ
  j : ℕ
  b : ℕ
  part : Part

def Label.index (z : Label) (i : Fin 3) : ℕ :=
  if i = 0 then z.a else if i = 1 then z.j else z.b

def Label.key (z : Label) (k : ℕ) := PatternIndex.code k z.a z.j z.b z.part
def Label.parent (z : Label) (k : ℕ) := z.j / 2^k

structure Eligible (h k u : ℕ) (p : Fin 96) (z : Label) : Prop where
  valid : PatternIndex.Valid k z.a z.j z.b
  anc : z.parent k = u
  key : z.key k = p
  repeatLeft : z.part = .right → z.a = z.j
  repeatRight : z.part = .left → z.b = z.j
  occupied : ∀ i, z.index i ∈ X.occupied h

def get (k u : ℕ) (p : Fin 96) : Label :=
  let v := PatternIndex.decode k u p
  ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩

theorem get_label (k : ℕ) (z : Label) (hv : PatternIndex.Valid k z.a z.j z.b) :
    get k (z.parent k) (z.key k) = z := by
  simp only [get, Label.parent, Label.key, PatternIndex.decode_code hv]

def pick (k u : ℕ) (p : Fin 96) (i : Fin 3) := (get k u p).index i

def row (h k u : ℕ) (p : Fin 96) (i : Fin 3) :=
  X.block h (pick k u p i)

def Uses (a : Part) (i : Fin 3) : Prop :=
  match a with
  | .left => i ≠ 2
  | .right => i ≠ 0
  | .joint => True

def slot (h k u : ℕ) (p : Fin 96) (d : D) : Slot where
  active := Eligible X h k u p (get k u p) ∧
    ∀ i, Uses (get k u p).part i →
      (X.block (h+k) u).lo ≤ cuts P i d ∧ cuts P i d ≤ (X.block (h+k) u).hi
  part := (get k u p).part
  score := (P.addr d).score
  origin i := (row X h k u p i).origin
  S := 2 ^ RankData.level P L d
  scale := L.scale (P.addr d).index
  block_pos := by positivity
  scale_pos := L.pos _
  scale_bound := L.lower _

def layout (m : ℕ) : Layout ℕ D where
  slices h k := X.slice h k (Full.resolution m k) (pick k)
  slots := slot P L X
  blocks := row X

def actual (d : D) (a : Part) : Label :=
  let h := RankData.level P L d
  ⟨leftRank P X d a / 2^h, X.center P d / 2^h, rightRank P X d a / 2^h, a⟩

theorem actual_index (d : D) (a : Part) (i : Fin 3) (hi : Uses a i) :
    (actual P L X d a).index i = X.index (RankData.level P L d) (physical P i d) := by
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases a <;>
    simp_all [Uses, actual, Label.index, RankData.index, physical,
      RankData.center, leftRank, rightRank]

variable {X} {h k u : ℕ} {p : Fin 96} {z : Label}

theorem Eligible.parent (e : Eligible X h k u p z) (i : Fin 3) :
    z.index i / 2^k = u := by
  unfold Label.index
  split
  · exact e.valid.joined.1.trans e.anc
  · split
    · exact e.anc
    · exact e.valid.joined.2.symm.trans e.anc

theorem Eligible.nested (e : Eligible X h k u p z) (i : Fin 3) :
    (X.block (h+k) u).lo ≤ (X.block h (z.index i)).lo ∧
      (X.block h (z.index i)).hi ≤ (X.block (h+k) u).hi :=
  X.block_nested (e.occupied i) (e.parent i)

variable (X)

/-- An active slot gets exactly the lists of its occupied descendants. -/
theorem placement (m : ℕ) (d : D) (k u : ℕ) (p : Fin 96)
    (ha : (slot P L X (RankData.level P L d) k u p d).active) :
    let h := RankData.level P L d
    Placed P L X m k d (((layout P L X m).slices h k).data u) p
      (slot P L X h k u p d) (row X h k u p) := by
  let h := RankData.level P L d
  have e : Eligible X h k u p (get k u p) := ha.1
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · exact fun i _ => X.slice_mark (pick := pick k) (p := p) (a := i) (e.occupied i) (e.parent i)
  · exact fun i _ => X.block_width _ _
  · intro i _
    change (2:ℝ)^h = ((X.block h (pick k u p i)).width : ℝ)
    rw [X.block_width, Nat.cast_pow, Nat.cast_ofNat]
  · intro i _
    rw [← physical_val]
    exact fun _ _ => X.block_rank (e.occupied i) (physical P i d)
  · intro i _
    rw [← physical_val]
    exact X.block_aligned (e.occupied i) (physical P i d)

theorem contents (h : ℕ) {i : ℕ} (hi : i ∈ X.occupied h) (d : D) (t : Fin 3) :
    (X.block h i).lo ≤ cuts P t d ∧ cuts P t d ≤ (X.block h i).hi ↔
      X.index h (physical P t d) = i := by
  rw [← physical_val, X.mem_block hi]

/-- Equality on used rows also determines the unused row. -/
theorem identify (d : D) (a : Part) (z : Label) (he : z.part = a)
    (hl : z.part = .right → z.a = z.j) (hr : z.part = .left → z.b = z.j)
    (hm : ∀ i, Uses a i → z.index i = (actual P L X d a).index i) :
    z = actual P L X d a := by
  obtain ⟨x,j,y,p⟩ := z
  change p = a at he
  subst p
  have hc := hm 1 (by unfold Uses; cases a <;> decide)
  cases a with
  | left =>
    have ha := hm 0 (by unfold Uses; decide)
    simp [actual, Label.index, leftRank, rightRank] at ha hc hr ⊢
    exact ⟨ha,hc,hr.trans hc⟩
  | right =>
    have hb := hm 2 (by unfold Uses; decide)
    simp [actual, Label.index, leftRank, rightRank] at hb hc hl ⊢
    exact ⟨hl.trans hc,hc,hb⟩
  | joint =>
    have ha := hm 0 (by unfold Uses; decide)
    have hb := hm 2 (by unfold Uses; decide)
    simp [actual, Label.index, leftRank, rightRank] at ha hb hc ⊢
    exact ⟨ha,hc,hb⟩

theorem occurs_iff (m : ℕ) (d : D) (a : Part) (k u : ℕ) (p : Fin 96) :
    (layout P L X m).occurs P L d a k u p ↔
      Eligible X (RankData.level P L d) k u p (actual P L X d a) := by
  let h := RankData.level P L d
  let z := get k u p
  constructor
  · rintro ⟨he, ⟨e, _⟩, hm⟩
    change Eligible X h k u p z at e
    change z.part = a at he
    have hz := identify P L X d a z he e.repeatLeft e.repeatRight (by
      intro i hi
      have hi' : Uses z.part i := he.symm ▸ hi
      exact ((contents P X h (e.occupied i) d i).mp (hm i hi')).symm.trans
        (actual_index P L X d a i hi).symm)
    exact hz ▸ e
  · intro e
    have he : z = actual P L X d a := by
      unfold z
      rw [← e.anc, ← e.key, get_label _ _ e.valid]
    have ez : Eligible X h k u p z := he.symm ▸ e
    have hm (i : Fin 3) (hi : Uses z.part i) :
        (X.block h (z.index i)).lo ≤ cuts P i d ∧ cuts P i d ≤ (X.block h (z.index i)).hi := by
      apply (contents P X h (ez.occupied i) d i).mpr
      rw [he] at hi ⊢
      exact (actual_index P L X d a i hi).symm
    have hepart : z.part = a := by rw [he]; rfl
    refine ⟨hepart, ⟨ez, ?_⟩, hm⟩
    intro i hi
    have hin := hm i hi
    exact ⟨(ez.nested i).1.trans hin.1, hin.2.trans (ez.nested i).2⟩

theorem occupied (d : D) (a : Part) (i : Fin 3) :
    (actual P L X d a).index i ∈ X.occupied (RankData.level P L d) := by
  let h := RankData.level P L d
  let z := P.addr d
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl | rfl <;> cases a <;>
    simp only [actual, Label.index, leftRank, rightRank, RankData.center,
      ↓reduceIte, reduceCtorEq, Ne.symm Fin.zero_ne_one,
      show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide] <;>
    exact X.index_mem _ _

theorem joined_root (d : D) (a : Part) :
    let z := actual P L X d a
    Shift.Joined z.a z.j z.b (H+1 - RankData.level P L d) := by
  let h := RankData.level P L d
  have hh : h ≤ H+1 := Nat.le_succ_of_le (L.height_le _)
  have he (i : Fin 3) : (actual P L X d a).index i / 2^(H+1-h) = 0 := by
    obtain ⟨t, _, ht⟩ := mem_image.mp (occupied P L X d a i)
    rw [← ht, ← X.index_add h, Nat.add_sub_of_le hh]
    exact Nat.div_eq_of_lt (X.bound _)
  have hl := he 0
  have hj := he 1
  have hr := he 2
  simp only [Label.index, ↓reduceIte, Ne.symm Fin.zero_ne_one, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide] at hl hj hr
  exact ⟨hl.trans hj.symm, hj.trans hr.symm⟩

theorem actual_valid (d : D) (a : Part) (hn : near P L X d a) :
    let z := actual P L X d a
    PatternIndex.Valid (distance P L X d a) z.a z.j z.b := by
  apply PatternIndex.Valid.of_meeting _ _ hn.1 hn.2 (joined_root P L X d a)
  · apply Nat.div_le_div_right
    unfold leftRank
    split
    · exact le_rfl
    · exact X.mono (P.addr d).left
  · apply Nat.div_le_div_right
    unfold rightRank
    split
    · exact le_rfl
    · exact X.mono (P.addr d).right

theorem only_location (d : D) (a : Part) (k u : ℕ) (p : Fin 96)
    (e : Eligible X (RankData.level P L d) k u p (actual P L X d a)) :
    near P L X d a ∧ k = distance P L X d a := by
  refine ⟨⟨e.valid.nearLeft, e.valid.nearRight⟩, ?_⟩
  have sp := Shift.meeting_spec (joined_root P L X d a)
  change k = Shift.meeting _ _ _ _
  apply Nat.le_antisymm
  · rcases e.valid.first with rfl | h
    · exact Nat.zero_le _
    · by_contra! hlt
      exact h (sp.2.1.mono (Nat.le_pred_of_lt hlt))
  · by_contra! hlt
    exact sp.2.2 _ hlt e.valid.joined

theorem layout_correct (m : ℕ) : (layout P L X m).Correct P L X m := by
  constructor
  · intro h _ k _
    exact X.slice_valid h k (q := Full.resolution m k) (by unfold Full.resolution; positivity)
      (pick k)
  · exact fun d k _ u _ p => placement P L X m d k u p
  · intro d a k _ u _ p hm
    exact only_location P L X d a k u p ((occurs_iff P L X m d a k u p).mp hm)
  · intro d a hn _
    let k := distance P L X d a
    let z := actual P L X d a
    refine ⟨z.parent k, X.ancestor_mem (X.index_mem _ (P.addr d).cut) k, z.key k,
      (occurs_iff P L X m d a k (z.parent k) (z.key k)).mpr ?_⟩
    refine ⟨actual_valid P L X d a hn, rfl, rfl, ?_, ?_, occupied P L X d a⟩
    · change a = .right → _
      intro ha
      simp [actual, leftRank, ha]
    · change a = .left → _
      intro ha
      simp [actual, rightRank, ha]
  · intro d a k _ u _ v _ p q hu hv
    have e := (occurs_iff P L X m d a k u p).mp hu
    have e' := (occurs_iff P L X m d a k v q).mp hv
    exact ⟨e.anc.symm.trans e'.anc, e.key.symm.trans e'.key⟩

end
end IntervalSums.Geometry
