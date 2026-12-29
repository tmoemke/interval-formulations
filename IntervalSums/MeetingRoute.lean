/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MarkRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport between blocks on opposite sides of a meeting

Fix a test and the two lists of turns leading from the meeting to
the source and target. The last turns in a state select precisely the
requested block. A unary transition has a single child port, which
may carry either the left or the right rank half. We account for the
missing half explicitly when summing the state equations.
-/
namespace IntervalSums.Comparison.Pivot.Band.MeetingRoute
open Classical Finset Flow Decorated
noncomputable section

variable {B : Type} {k : ℕ} (turn : B → Fin (2^k)) {W : Rules B}
    {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}

/-- The suffix of length d is read as a binary integer j. -/
def visit (e d j : ℕ) (s : Decorated.State n H D S B) : Prop :=
  s.1.level.val = e ∧ ∃ b, s.2 = some b ∧ (turn b).val % 2^d = j

/-- Rank direction of a child, independently of its port number. -/
def sends (bit : Bool) (t : Tuple P X δ H D W) : Prop :=
  match Ordinary.kids (base t) with
  | .leaf => False
  | .unary _ => Ordinary.move (base t) = if bit then .right else .left
  | .split _ _ => True

private theorem suffix {d : ℕ} (hd : d+1 ≤ k) (j : ℕ) (bit : Bool)
    {b u : B} {side : Bool} (hu : turn u = Turns.descend (turn b) side) :
    (turn u).val % 2^(d+1) = 2*j + bit.toNat ↔
      (turn b).val % 2^d = j ∧ side = bit := by
  have ho := Packets.inherit_offset 0 d (turn b).val side.toNat (by cases side <;> decide)
  norm_num [Packets.offset] at ho
  rw [hu,Turns.descend,Turns.suffix hd,ho]
  cases side <;> cases bit <;> simp <;> omega

theorem children (ht : MarkRoute.Tracks W turn) (e : ℕ) {d : ℕ} (hd : d+1 ≤ k)
    (j : ℕ) (bit : Bool) (t : Tuple P X δ H D W) :
    let G := grammar P X δ H D W
    let a : Decorated.State n H D S B → Prop := visit turn e (d+1) (2*j + bit.toNat)
    (Route.onward G a t ↔ visit turn (e+1) d j (src t) ∧ sends bit t) ∧
      (Route.carries G a t .left → ¬ Route.carries G a t .right) := by
  obtain ⟨⟨⟨⟨s,m,kids⟩,hs⟩,b,p,q⟩,ex⟩ := t
  dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
  dsimp only at hs
  cases hs <;> cases ex <;>
    simp [Route.onward,Route.carries,System.port,grammar,Decorated.kids,pair,
      Ordinary.kids,Ordinary.move,Ordinary.src,visit,sends]
  · cases bit <;> simp
  · rename_i v hh _ _ _ _ _ b p ok
    rw [hh,suffix turn hd j bit ((ht _ _ _ _ _ _ _ ok).1 p rfl)]
    cases bit <;> simp
  · rename_i v hh _ _ _ _ _ b p ok
    rw [hh,suffix turn hd j bit ((ht _ _ _ _ _ _ _ ok).2 p rfl)]
    cases bit <;> simp
  rename_i i a v u hh hu _ _ _ _ _ _ _ _ _ b p q ok
  obtain ⟨hl,hr⟩ := ht _ _ _ _ _ _ _ ok
  rw [hh,hu,suffix turn hd j bit (hl p rfl),suffix turn hd j bit (hr q rfl)]
  cases bit <;> simp

variable [Fintype S] [Fintype A] [Fintype B]

def mass (f : Tuple P X δ H D W → ℝ) (e d j : ℕ) :=
  ∑ t with visit turn e d j (src t), f t

theorem step (ht : MarkRoute.Tracks W turn) (f : Tuple P X δ H D W → ℝ)
    (e : ℕ) {d : ℕ} (hd : d+1 ≤ k) (j : ℕ) (bit : Bool)
    (hf : ∀ s, visit turn e (d+1) (2*j + bit.toNat) s →
      Conserved (grammar P X δ H D W) s f) :
    mass turn f e (d+1) (2*j + bit.toNat) =
      ∑ t with visit turn (e+1) d j (src t) ∧ sends bit t, f t := by
  let G := grammar P X δ H D W
  let a : Decorated.State n H D S B → Prop := visit turn e (d+1) (2*j + bit.toNat)
  have eq := sum_congr (s₁ := univ.filter a) rfl (fun s hs => hf s (mem_filter.mp hs).2)
  change (∑ s with a s, portSum G s .source f) =
    ∑ s with a s, (portSum G s .left f + portSum G s .right f) at eq
  rw [sum_add_distrib,Route.at_port,Route.at_port,Route.at_port,← sum_add_distrib] at eq
  rw [mass,sum_filter,sum_filter]
  refine Eq.trans ?_ (eq.trans ?_)
  · simp [Route.carries,System.port,G,grammar,a]
  refine sum_congr rfl fun t _ => ?_
  obtain ⟨he,hd'⟩ := children turn ht e hd j bit t
  change Route.carries G a t .left → ¬ Route.carries G a t .right at hd'
  simp only [← he]
  change _ = if Route.onward G a t then f t else 0
  by_cases hl : Route.carries G a t .left
  · simp [Route.onward,hl,hd' hl]
  simp [Route.onward,hl]

/-- The first turn is the head of the list. -/
def address (j : ℕ) (p : List Bool) : ℕ := p.foldl (fun u b => 2*u + b.toNat) j

/-- Balance is required only on the chosen edges, starting at the
child of the meeting. The final block is at height e. -/
def Along (f : Tuple P X δ H D W → ℝ) (e : ℕ) : ℕ → ℕ → List Bool → Prop
  | _, _, [] => True
  | d, j, bit :: p =>
    (∀ s, visit turn (e+p.length) (d+1) (2*j + bit.toNat) s →
      Conserved (grammar P X δ H D W) s f) ∧
      Along f e (d+1) (2*j + bit.toNat) p

/-- A missing child ends this particular path. The correction term
records the test mass at exactly those ends. -/
def missed (f : Tuple P X δ H D W → ℝ) (e : ℕ) : ℕ → ℕ → List Bool → ℝ
  | _, _, [] => 0
  | d, j, bit :: p =>
    (∑ t with visit turn (e+p.length+1) d j (src t) ∧ ¬ sends bit t, f t) +
      missed f e (d+1) (2*j + bit.toNat) p

theorem missed_nonneg {f : Tuple P X δ H D W → ℝ} (hf : ∀ t, 0 ≤ f t) (e d j : ℕ)
    (p : List Bool) : 0 ≤ missed turn f e d j p := by
  induction p generalizing d j with
  | nil => exact le_rfl
  | cons bit p ih =>
    rw [missed]
    exact add_nonneg (sum_nonneg fun t _ => hf t) (ih _ _)

theorem account (ht : MarkRoute.Tracks W turn) (f : Tuple P X δ H D W → ℝ)
    (e d j : ℕ) (p : List Bool) (hd : d+p.length ≤ k) (hf : Along turn f e d j p) :
    mass turn f e (d+p.length) (address j p) + missed turn f e d j p =
      mass turn f (e+p.length) d j := by
  induction p generalizing d j with
  | nil => exact add_zero _
  | cons bit p ih =>
    rw [List.length_cons] at hd ⊢
    rw [Along] at hf
    rw [missed,show d+(p.length+1) = d+1+p.length by omega,← Nat.add_assoc e,
      show address j (bit :: p) = address (2*j + bit.toNat) p from rfl,add_left_comm,
      ih (d+1) _ (by omega) hf.2,step turn ht f _ (by omega) _ bit hf.1]
    rw [mass,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : sends bit t <;> simp [h]

/-- View the mass of one arm from the meeting tuple. The first
direction selects the child. Subsequent directions lie in that subtree. -/
theorem arm (ht : MarkRoute.Tracks W turn) (f : Tuple P X δ H D W → ℝ)
    (e : ℕ) (bit : Bool) (p : List Bool) (hd : p.length+1 ≤ k)
    (hf : Along turn f e 0 0 (bit :: p)) :
    mass turn f e (p.length+1) (address bit.toNat p) + missed turn f e 1 bit.toNat p =
      ∑ t with MarkRoute.source (e+p.length+1) (src t), if sends bit t then f t else 0 := by
  simp only [Along,Nat.zero_add,Nat.mul_zero] at hf
  rw [Nat.add_comm p.length,account turn ht f e 1 bit.toNat p (by omega) hf.2,
    show bit.toNat = 2*0 + bit.toNat by simp]
  rw [step turn ht f (e+p.length) (d := 0) (by omega) 0 bit (by simpa using hf.1),
    sum_filter,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  have he : visit turn (e+p.length+1) 0 0 (src t) ↔
      MarkRoute.source (e+p.length+1) (src t) := by
    simp [visit,MarkRoute.source,Option.isSome_iff_exists,Nat.mod_one]
  simp only [he,ite_and]

omit [Fintype S] [Fintype A] [Fintype B] in
theorem split_iff (t : Tuple P X δ H D W) (bit : Bool) :
    (∃ v u, kids t = .split v u) ↔ sends bit t ∧ sends (!bit) t := by
  unfold sends Decorated.kids
  cases Ordinary.kids (base t) <;> cases bit <;> simp [pair]
  all_goals cases Ordinary.move (base t) <;> simp

variable (f g : Tuple P X δ H D W → ℝ) (e : ℕ) (side : Bool) (p q : List Bool)

/-- Sum at the specified block below one arm of a meeting. -/
def atBlock :=
  mass turn f e (p.length+1) (address side.toNat p)

/-- Exact conservation between opposite children. A test supported on
an interaction vanishes when its partner is missing at the meeting.
The displayed corrections count all later gaps in either path. -/
theorem through (ht : MarkRoute.Tracks W turn) (hd : p.length+1 ≤ k)
    (he : p.length = q.length)
    (hf : Along turn f e 0 0 (side :: p)) (hg : Along turn g e 0 0 ((!side) :: q))
    (hs : ∀ t, MarkRoute.source (e+p.length+1) (src t) →
      sends side t → ¬ sends (!side) t → f t = 0)
    (ht' : ∀ t, MarkRoute.source (e+p.length+1) (src t) →
      sends (!side) t → ¬ sends side t → g t = 0)
    (hm : ∀ t, MarkRoute.source (e+p.length+1) (src t) →
      (∃ v u, kids t = .split v u) → f t = g t) :
    atBlock turn f e side p + missed turn f e 1 side.toNat p =
      atBlock turn g e (!side) q + missed turn g e 1 (!side).toNat q := by
  rw [atBlock,atBlock,arm turn ht f e side p hd hf,
    arm turn ht g e (!side) q (by omega) hg,← he]
  refine sum_congr rfl fun t ht => ?_
  have hr := (mem_filter.mp ht).2
  split_ifs with h₁ h₂ h₂
  · exact hm t hr ((split_iff t side).mpr ⟨h₁,h₂⟩)
  · exact hs t hr h₁ h₂
  · exact (ht' t hr h₂ h₁).symm
  · rfl

/-- For a nonnegative test, a missing child on the path back to the
target can only reduce its mass. It suffices to dominate the target
test at a split. The source test can include additional occurrences,
for example after discarding restrictions on the other source. -/
theorem transport (ht : MarkRoute.Tracks W turn) (hd : p.length+1 ≤ k)
    (he : p.length = q.length)
    (hf : Along turn f e 0 0 (side :: p)) (hg : Along turn g e 0 0 ((!side) :: q))
    (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (hs : missed turn f e 1 side.toNat p = 0)
    (ht' : ∀ t, MarkRoute.source (e+p.length+1) (src t) →
      sends (!side) t → ¬ sends side t → g t = 0)
    (hm : ∀ t, MarkRoute.source (e+p.length+1) (src t) →
      (∃ v u, kids t = .split v u) → g t ≤ f t) :
    atBlock turn g e (!side) q ≤ atBlock turn f e side p := by
  refine (le_add_of_nonneg_right (missed_nonneg turn hg₀ e 1 (!side).toNat q)).trans ?_
  unfold atBlock
  have h := arm turn ht f e side p hd hf
  rw [hs,add_zero] at h
  rw [h,arm turn ht g e (!side) q (by omega) hg,← he]
  refine sum_le_sum fun t ht => ?_
  have hr := (mem_filter.mp ht).2
  split_ifs with h₁ h₂ h₂
  · exact hm t hr ((split_iff t side).mpr ⟨h₂,h₁⟩)
  · exact (ht' t hr h₁ h₂).le
  · exact hf₀ t
  · exact le_rfl

/-- Local checks for missing children imply vanishing of the entire
correction on the source arm. -/
def blocked (e : ℕ) (t : Tuple P X δ H D W) : ℕ → ℕ → List Bool → Prop
  | _, _, [] => False
  | d, j, bit :: p =>
    (visit turn (e+p.length+1) d j (src t) ∧ ¬ sends bit t) ∨
      blocked e t (d+1) (2*j + bit.toNat) p

theorem missed_zero (d j : ℕ)
    (hz : ∀ t, blocked turn e t d j p → f t = 0) : missed turn f e d j p = 0 := by
  induction p generalizing d j with
  | nil => rfl
  | cons bit p ih =>
    simp only [blocked] at hz
    rw [missed,sum_eq_zero (fun t ht => hz t (Or.inl (mem_filter.mp ht).2)),zero_add]
    exact ih _ _ (fun t h => hz t (Or.inr h))

/-- The visited states below the meeting. -/
def onPath (e : ℕ) (s : Decorated.State n H D S B) : ℕ → ℕ → List Bool → Prop
  | _, _, [] => False
  | d, j, bit :: p =>
    visit turn (e+p.length) (d+1) (2*j + bit.toNat) s ∨
      onPath e s (d+1) (2*j + bit.toNat) p

theorem along_of_conserved (d j : ℕ)
    (hc : ∀ s, onPath turn e s d j p → Conserved (grammar P X δ H D W) s f) :
    Along turn f e d j p := by
  induction p generalizing d j with
  | nil => exact trivial
  | cons bit p ih =>
    simp only [onPath] at hc
    exact ⟨fun s h => hc s (Or.inl h),ih _ _ (fun s h => hc s (Or.inr h))⟩

/-- A fixed descriptor and probe transcript are transported using the
original row equations. A raw observation can be fixed in the rows. -/
theorem along_of_rows {m l U a b s : ℕ} {hU : 0 < U} {x : Anchor.Search.Requests} {C : Type}
    {E : Finset (Fin x.size) → Type} [∀ K, Fintype (E K)]
    (L : Tuple P X δ H D W → Rows C x s b U E) (t : Seed U hU) (F : Scale x m a b s)
    (rules : ∀ K, E K → Fin x.size → Rule l) {K : Finset (Fin x.size)}
    (hk : K.card ≤ s) (u : E K) (z : Replies x.size (walks s b) U)
    (hb : ∀ i, onPath turn e i 0 0 p → Balanced L (grammar P X δ H D W) i K) :
    Along turn (fun j => wt (L j) t F rules K u z) e 0 0 p :=
  along_of_conserved turn _ e p 0 0 fun i hi => wt_balance L t F rules hk (hb i hi) u z

end
end IntervalSums.Comparison.Pivot.Band.MeetingRoute
