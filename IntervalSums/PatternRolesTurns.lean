/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading inherited source distances from the turn field

At most m target levels survive simultaneously. Keeping the last
m + Full.cap m turns is enough to reconstruct both directional
records of every one of these levels at the child as well as the
parent. No absolute rank or word-dependent table is needed.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Decorated Flow Flow.System
noncomputable section

variable {m K : ℕ}

def ancestor (m : ℕ) (u : Fin (2^K)) (t : ℕ) : Fin (2^Full.cap m) :=
  Turns.memory _ (u.val / 2^t)

theorem ancestor_memory {t : ℕ} (ht : t + Full.cap m ≤ K) (j : ℕ) :
    ancestor m (Turns.memory K j) t = Turns.memory _ (j / 2^t) := by
  apply Fin.ext
  have hd : 2^t * 2^Full.cap m ∣ (2^K : ℕ) := by
    rw [← Nat.pow_add]
    exact Nat.pow_dvd_pow _ ht
  change j % 2^K / 2^t % 2^Full.cap m = j / 2^t % 2^Full.cap m
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self]

theorem ancestor_descend {t : ℕ} (ht : t+1 + Full.cap m ≤ K) (u : Fin (2^K)) (a : Bool) :
    ancestor m (Turns.descend u a) (t+1) = ancestor m u t := by
  have he : (2*u.val + a.toNat) / 2 = u.val := by
    cases a <;> simp
    omega
  rw [Turns.descend,ancestor_memory ht,Nat.pow_succ',← Nat.div_div_eq_div_mul,he]
  rfl

/-- Only records strictly before the cap can serve an active neighbor.
An unused direction can be padded with the distance zero. -/
def lookup (H m i : ℕ) (u : Fin (2^Full.cap m)) (a : Bool) : Fin (Full.cap m) :=
  if h : ∃ k : Fin (Full.cap m), Shift.Records H i (Full.cap m) (u.val * 2^i) a k.val
    then h.choose else singleton m

theorem lookup_record {H i r : ℕ} {a : Bool} (k : Fin (Full.cap m))
    (hk : Shift.Records H i (Full.cap m) r a k.val) :
    lookup H m i (Turns.memory _ (r / 2^i)) a = k := by
  have ht := (Turns.records k.isLt.le H i r a).mp hk
  unfold lookup
  split
  · rename_i h
    exact Fin.ext (Shift.Records.unique h.choose_spec ht)
  · rename_i h
    exact (h ⟨k,ht⟩).elim

variable {n H D : ℕ} {A S I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    {t : Tuple P X δ H D W} {v s : State n H D S B} {turn : B → Fin (2^K)}

def distancesAt (m : ℕ) (turn : B → Fin (2^K)) (s : State n H D S B) : Distance m :=
  fun i => lookup H m i
    (ancestor m ((s.2.map turn).getD (Turns.memory K 0)) (i - s.1.level.val))

/-- The suffix at any descendant within the window recovers a given
directional record at the target. -/
theorem read_record {i r : ℕ} {a : Bool} {b : B}
    (hK : m + Full.cap m ≤ K) (hb : s.2 = some b)
    (hu : turn b = Turns.memory K (r / 2^s.1.level.val))
    (hl : s.1.level.val ≤ i) (hi : i ≤ s.1.level.val + m)
    (k : Fin (Full.cap m)) (hk : Shift.Records H i (Full.cap m) r a k.val) :
    distancesAt m turn s i a = k := by
  have hw : i - s.1.level.val + Full.cap m ≤ K := by omega
  simp only [distancesAt,hb,Option.map_some,Option.getD_some,hu,ancestor_memory hw]
  rw [Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le hl]
  exact lookup_record k hk

theorem inherited (hK : m + Full.cap m ≤ K)
    (hv : Schedule.Below v s) (hf : Schedule.Follows turn v s) (hl : v.2 ≠ none) :
    Agrees (distancesAt m turn v) (distancesAt m turn s) v.1.level.val := by
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp hl
  obtain ⟨b,a,hb,ha⟩ := hf c hc
  have he := (hv hl).2.1
  intro i hi hu
  have ht : (i - s.1.level.val)+1 + Full.cap m ≤ K := by omega
  have hd : i - v.1.level.val = (i - s.1.level.val)+1 := by omega
  simp only [distancesAt,hc,hb,Option.map_some,Option.getD_some,ha,hd,ancestor_descend ht]

def ofTurns (m : ℕ) (turn : B → Fin (2^K)) (L : Levels I H) (w : Z → ℝ)
    (p : Z → Bool → Option Bool) : Schedule P H D m B :=
  ⟨L,w,p,distancesAt m turn⟩

namespace Schedule

variable [DecidableEq (Tuple P X δ H D W)] {x : Flow.Tree (Tuple P X δ H D W)}
    (d : Schedule P H D m B)

def atChild (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (hv : (kids t).Has v) : d.Incoming v ↪ d.Local (src t) := by
  by_cases hl : v.2 = none
  · exact ⟨fun z => ((d.empty_continuation v hl).false (d.fromSource v z)).elim,
      fun z => ((d.empty_continuation v hl).false (d.fromSource v z)).elim⟩
  · have hg := occupied hw hx ht hv
    exact d.fromChild hg.1 (by rw [hd]; exact inherited hK hg.1 hg.2 hl)

/-- The role component of the restriction required at every occupied
port, including unary transitions and final zero-arc paths. -/
def atPort (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar P X δ H D W).Valid s x)
    (ht : 0 < x.count t) (i : Port) (hi : (grammar P X δ H D W).port t i = some v) :
    d.Incoming v ↪ d.Local (src t) := by
  by_cases he : src t = v
  · subst v
    exact d.fromSource _
  · exact d.atChild hK hw hd hx ht ((port_cases i hi).resolve_left he)

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
