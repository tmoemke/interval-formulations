/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Relative
public import IntervalSums.MeetingPacket

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a correction from local messages

The procedure uses the physical interval of the meeting and the outcomes
of comparisons with rounded cells. Even for a vacant candidate it is safe
to route all thresholds. The two endpoint comparisons agree and hence
reject. No occupancy flag needs to be inferred from unequal physical cuts.
-/

namespace IntervalSums.Geometry
open Rounding Finset Classical
noncomputable section

abbrev Tests := Fin 3 → ℕ → Prop

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H)

def relIndex (k u : ℕ) (p : Fin 96) (i : Fin 3) := pick k 0 p i + u*2^k

def inRange (l r : ℕ) (d : D) (a : Part) :=
  ∀ i, Uses a i → l ≤ cuts P i d ∧ cuts P i d ≤ r

def passes (l r k q : ℕ) (p : Fin 96) (d : D) (t : Tests) :=
  let z := get k 0 p
  Allowed k 0 p z ∧ inRange P l r d z.part ∧
    ∀ i, Uses z.part i → t i 0 ∧ ¬ t i q

def estimate (h k q : ℕ) (p : Fin 96) (t : Tests) (i : Fin 3) : ℝ :=
  (pick k 0 p i : ℝ) * 2^h + (2:ℝ)^h / q *
    ∑ ν ∈ range (q-1), if t i (ν+1) then 1 else 0

def localValue (l r h k q : ℕ) (p : Fin 96) (d : D) (t : Tests) : ℝ :=
  let R := estimate h k q p t
  let s := L.scale (P.addr d).index
  if passes P l r k q p d t then
    (P.addr d).score.correction (get k 0 p).part (answer s (R 0) (R 1)) (answer s (R 1) (R 2))
  else 0

variable {h k u q : ℕ} {p : Fin 96}

theorem Allowed.relIndex (e : Allowed k 0 p (get k 0 p)) (u : ℕ) (i : Fin 3) :
    pick k u p i = relIndex k u p i := by
  have he := (allowed_add k u p _).mpr e
  unfold pick
  rw [he.decode,Label.index_add]
  rfl

theorem Allowed.descendant (e : Allowed k 0 p (get k 0 p)) (u : ℕ) (i : Fin 3) :
    Geometry.relIndex k u p i / 2^k = u := by
  unfold Geometry.relIndex pick
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),e.parent,zero_add]

theorem Allowed.kind (e : Allowed k 0 p (get k 0 p)) (u : ℕ) :
    (get k u p).part = (get k 0 p).part := by
  rw [((allowed_add k u p _).mpr e).decode]
  rfl

theorem Allowed.used (e : Allowed k 0 p (get k 0 p)) (i : Fin 3) :
    ∃ j, Uses (get k 0 p).part j ∧ pick k 0 p j = pick k 0 p i := by
  by_cases hu : Uses (get k 0 p).part i
  · exact ⟨i,hu,rfl⟩
  refine ⟨1,by unfold Uses; cases (get k 0 p).part <;> decide,?_⟩
  cases ha : (get k 0 p).part with
  | left =>
    have : i = 2 := by simpa [Uses,ha] using hu
    subst i
    exact (e.repeatRight ha).symm
  | right =>
    have : i = 0 := by simpa [Uses,ha] using hu
    subst i
    exact (e.repeatLeft ha).symm
  | joint => simp [Uses,ha] at hu

abbrev data (h k q u : ℕ) := (X.slice h k q (pick k)).data u

variable [Fintype D] (w : D → ℝ) (R : ℕ) (d : D)

def test (l r : ℕ) (i : Fin 3) (v : ℕ) : Prop :=
  let T := Grid.coord n w (cuts P)
  let g := Grid.width (T (r+1) - T l)
  Grid.origin g (T l) + v * (g/R) ≤ T (cuts P i d)

def readCell (l r : ℕ) (a : ℕ) : ℕ :=
  let T := Grid.coord n w (cuts P)
  let g := Grid.width (T (r+1) - T l)
  Grid.cell (Grid.origin g (T l)) (g/R) (T a)

def scan (h k q u : ℕ) (p : Fin 96) (i : Fin 3) (ν : ℕ) : ℕ :=
  let M := X.block (h+k) u
  readCell P w R M.lo M.hi (Route.position X h k u (relIndex k u p i) q ν)

def tests (h k q u : ℕ) (p : Fin 96) : Tests :=
  let M := X.block (h+k) u
  fun i ν => test P w R d M.lo M.hi i (scan P X w R h k q u p i ν)

theorem agree (e : Allowed k 0 p (get k 0 p)) (i : Fin 3)
    (hi : relIndex k u p i ∈ X.occupied h) (hq : 0 < q) (ν : ℕ) (hν : ν ≤ q) :
    (data X h k q u).hit n w (cuts P) R p d true i ν ↔ tests P X w R d h k q u p i ν := by
  have ho : pick k u p i ∈ X.occupied h := (e.relIndex u i).symm ▸ hi
  have ha : pick k u p i / 2^k = u := by rw [e.relIndex]; exact e.descendant u i
  have he : (data X h k q u).mark p i = (X.block h (pick k u p i)).mark q :=
    X.slice_mark ho ha
  unfold Meeting.hit tests scan
  rw [he, e.relIndex, Route.position_eq X hi (e.descendant u i) hq hν]
  simp only [if_true]
  rfl

theorem pass_occupied (hu : u ∈ X.occupied (h+k)) (hq : 0 < q)
    (hp : passes P (X.block (h+k) u).lo (X.block (h+k) u).hi k q p d
      (tests P X w R d h k q u p)) (i : Fin 3) :
    relIndex k u p i ∈ X.occupied h := by
  obtain ⟨j,hj,he⟩ := hp.1.used i
  have hj' : relIndex k u p j = relIndex k u p i := by simp [relIndex,he]
  by_contra hv
  obtain ⟨h0,h1⟩ := hp.2.2 j hj
  apply h1
  unfold tests scan at h0 ⊢
  rw [hj',Route.vacant X hu hv hq le_rfl,← hj']
  exact h0

theorem accept_iff (hu : u ∈ X.occupied (h+k)) (hq : 0 < q) :
    (data X h k q u).accept n w (cuts P) R p d (slot P L X h k u p d) true ↔
      passes P (X.block (h+k) u).lo (X.block (h+k) u).hi k q p d
        (tests P X w R d h k q u p) := by
  let t := tests P X w R d h k q u p
  let M := X.block (h+k) u
  change ((Eligible X h k u p (get k u p) ∧ inRange P M.lo M.hi d (get k u p).part) ∧
     ∀ i, Uses (get k u p).part i →
       (data X h k q u).hit n w (cuts P) R p d true i 0 ∧
       ¬ (data X h k q u).hit n w (cuts P) R p d true i q) ↔ _
  rw [eligible_relative]
  constructor
  · rintro ⟨⟨⟨e,ho⟩,hl⟩,he⟩
    rw [e.kind] at hl he
    refine ⟨e,hl,fun i hi => ?_⟩
    exact ⟨(agree P X w R d e i (ho i) hq 0 (Nat.zero_le _)).mp (he i hi).1,
      mt (agree P X w R d e i (ho i) hq q le_rfl).mpr (he i hi).2⟩
  · intro hp
    have e := hp.1
    have ho := pass_occupied P X w R d hu hq hp
    rw [e.kind]
    refine ⟨⟨⟨e,ho⟩,hp.2.1⟩,fun i hi => ?_⟩
    exact ⟨(agree P X w R d e i (ho i) hq 0 (Nat.zero_le _)).mpr (hp.2.2 i hi).1,
      mt (agree P X w R d e i (ho i) hq q le_rfl).mp (hp.2.2 i hi).2⟩

theorem estimate_eq (hh : RankData.level P L d = h)
    (e : Allowed k 0 p (get k 0 p)) (i : Fin 3)
    (hi : relIndex k u p i ∈ X.occupied h) (hq : 0 < q) :
    (data X h k q u).rank n w (cuts P) R p d (slot P L X h k u p d) true i =
      estimate h k q p (tests P X w R d h k q u p) i + u * (2:ℝ)^k * 2^h := by
  have he : (∑ ν ∈ range (q-1), if (data X h k q u).hit n w (cuts P) R p d true i (ν+1)
      then (1:ℝ) else 0) = ∑ ν ∈ range (q-1), if tests P X w R d h k q u p i (ν+1)
      then (1:ℝ) else 0 := by
    refine sum_congr rfl fun ν hν => if_congr (agree P X w R d e i hi hq _ ?_) rfl rfl
    have := mem_range.mp hν
    omega
  unfold Meeting.rank estimate
  rw [show (data X h k q u).q = q from rfl,he]
  simp only [slot,row,X.block_origin,e.relIndex u i,relIndex,hh]
  push_cast
  ring

/-- A transition needs only its interval, height, distance, and the cell
readings of the three rows. The unknown rank origin cancels in both answers. -/
theorem localValue_eq (hu : u ∈ X.occupied (h+k)) (hq : 0 < q)
    (hh : RankData.level P L d = h) (p : Fin 96) :
    (data X h k q u).eval n w (cuts P) R p d (slot P L X h k u p d) true =
      localValue P L (X.block (h+k) u).lo (X.block (h+k) u).hi h k q p d
        (tests P X w R d h k q u p) := by
  unfold Meeting.eval localValue
  dsimp only
  rw [accept_iff P L X w R d hu hq]
  split
  · rename_i hp
    have ho := pass_occupied P X w R d hu hq hp
    have he (i) := estimate_eq P L X w R d hh hp.1 i (ho i) hq
    unfold Meeting.raw
    dsimp only
    rw [he 0, he 1, he 2,answer_shift,answer_shift]
    simp only [slot,hp.1.kind u]
  · rfl

end
end IntervalSums.Geometry
