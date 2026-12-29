/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Incoming
public import IntervalSums.Protocol
public import IntervalSums.Inherit
public import IntervalSums.TestTransport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transport along the original verification path of one rank mark

The source rank interval starts at relative rank zero. A descendant
carries the mark exactly while the threshold is strictly inside its rank
interval. The recent turns determine that interval. Both bounds are
strict, so a mark resolved at a split is never sent to either child.

This uses only the turn update of a decorated ordinary grammar. The
additional fields of a label, including other copies of a pivot, do
not enter the routing test.
-/
namespace IntervalSums.Comparison.Pivot.Band.MarkRoute
open Classical Finset Flow Decorated Packets
noncomputable section

variable {B : Type} {k : ℕ} (W : Rules B) (turn : B → Fin (2^k))

/-- The suffix of turns is updated even for unary nodes. The first
child port of a unary node can represent the right half. -/
def Tracks : Prop :=
  ∀ e l j u b p q, W.node e l j u b p q →
    (∀ v, p = some v → turn v = Turns.descend (turn b) false) ∧
    (∀ v, q = some v → turn v = Turns.descend (turn b) true)

theorem protocol_tracks {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) [Fintype D] (w : D → ℝ) (m : ℕ) :
    Tracks (Protocol.rules P L w m) (fun b => b.2.2) := by
  intro e l j u b p q h
  change Protocol.step P L w (e-1) l j u b p q at h
  constructor
  · rintro v rfl
    exact h.2.1
  rintro v rfl
  exact h.2.2.1

variable (h z : ℕ)

/-- Left rank endpoint relative to the block at height h. -/
def start (e : ℕ) (b : B) := offset e (h-e) (turn b).val

def pending (e : ℕ) (b : B) : Prop :=
  e < h ∧ h-e ≤ k ∧ start turn h e b < z ∧ z < start turn h e b + 2^e

theorem child_start {e : ℕ} {b v : B} {bit : Bool} (he : e < h) (hk : h-e ≤ k)
    (hv : turn v = Turns.descend (turn b) bit) :
    start turn h e v = start turn h (e+1) b + bit.toNat * 2^e := by
  unfold start
  rw [hv,Turns.descend,offset,Turns.suffix hk,← offset,show h-e = h-(e+1)+1 by omega]
  exact inherit_offset _ _ _ _ (by cases bit <;> decide)

theorem pending_parent {e : ℕ} {b v : B} {bit : Bool}
    (hv : turn v = Turns.descend (turn b) bit) (hp : pending turn h z e v) :
    e+1 = h ∨ pending turn h z (e+1) b := by
  obtain ⟨he,hk,hl,hr⟩ := hp
  rw [child_start turn h he hk hv] at hl hr
  by_cases ha : e+1 = h
  · exact Or.inl ha
  right
  refine ⟨by omega,by omega,?_,?_⟩
  · exact (Nat.le_add_right ..).trans_lt hl
  rw [pow_succ]
  cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true,zero_mul,one_mul] at hr <;> omega

theorem pending_disjoint {e : ℕ} {b v u : B}
    (hv : turn v = Turns.descend (turn b) false)
    (hu : turn u = Turns.descend (turn b) true)
    (hl : pending turn h z e v) (hr : pending turn h z e u) : False := by
  have ha := hl.2.2.2
  have hb := hr.2.2.1
  rw [child_start turn h hl.1 hl.2.1 hv] at ha
  rw [child_start turn h hr.1 hr.2.1 hu] at hb
  simp only [Bool.toNat_false,Bool.toNat_true,zero_mul,one_mul,add_zero] at ha hb
  exact ha.not_ge hb.le

variable {n H D : ℕ} {A S I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ}

def active (s : Decorated.State n H D S B) : Prop :=
  ∃ b, s.2 = some b ∧ pending turn h z s.1.level.val b

def source (s : Decorated.State n H D S B) : Prop :=
  s.1.level.val = h ∧ s.2.isSome

variable {W}

theorem branching (hturn : Tracks W turn) (t : Tuple P X δ H D W) :
    let G := grammar P X δ H D W
    let a : Decorated.State n H D S B → Prop := active turn h z
    (Route.onward G a t → source h (src t) ∨ Route.carries G a t .source) ∧
    (Route.carries G a t .left → ¬ Route.carries G a t .right) := by
  obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
  dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
  dsimp only at ht
  cases ht <;> cases ex <;>
    simp [Route.onward,Route.carries,System.port,grammar,src,Decorated.kids,pair,
      Ordinary.kids,Ordinary.src,active,source]
  · rename_i v hh _ _ _ _ _ b p ok
    rw [hh]
    exact pending_parent turn h z ((hturn _ _ _ _ _ _ _ ok).1 p rfl)
  · rename_i v hh _ _ _ _ _ b p ok
    rw [hh]
    exact pending_parent turn h z ((hturn _ _ _ _ _ _ _ ok).2 p rfl)
  rename_i i a v u hh hu _ _ _ _ _ _ _ _ _ b p q ok
  rw [hh,hu]
  obtain ⟨hl,hr⟩ := hturn _ _ _ _ _ _ _ ok
  exact ⟨fun h₀ => Or.elim h₀ (pending_parent turn h z (hl p rfl)) (pending_parent turn h z (hr q rfl)),
    pending_disjoint turn h z (hl p rfl) (hr q rfl)⟩

theorem uniquePath (hturn : Tracks W turn) (f : Tuple P X δ H D W → ℝ) :
    Route.uniquePath (grammar P X δ H D W) (active turn h z) f :=
  fun t _ => (branching turn h z hturn t).2

/-- Keeping a role or header in addition to the mark cannot create
a second child carrying the same test. -/
theorem uniquePath_of_sub (hturn : Tracks W turn) (f : Tuple P X δ H D W → ℝ)
    {a : Decorated.State n H D S B → Prop} (ha : ∀ s, a s → active turn h z s) :
    Route.uniquePath (grammar P X δ H D W) a f := by
  rintro t _ ⟨v,hv,lv⟩ ⟨u,hu,ru⟩
  exact (branching turn h z hturn t).2 ⟨v,hv,ha v lv⟩ ⟨u,hu,ha u ru⟩

/-- A source may be its own verifier, for instance at a split
threshold or when the indicated child is absent. -/
def verifies (t : Tuple P X δ H D W) :=
  (source h (src t) ∨ active turn h z (src t)) ∧
    ¬ Route.onward (grammar P X δ H D W) (active turn h z) t

variable [Fintype S] [Fintype A] [Fintype B]

theorem transport (hturn : Tracks W turn) (f : Tuple P X δ H D W → ℝ)
    (hf : ∀ s, active turn h z s → Conserved (grammar P X δ H D W) s f) :
    (∑ t with source h (src t), f t) = ∑ t with verifies turn h z t, f t := by
  let G := grammar P X δ H D W
  let a : Decorated.State n H D S B → Prop := active turn h z
  have ht := Route.transport G a f (uniquePath turn h z hturn f) hf
  rw [← sub_eq_zero,sum_filter,sum_filter,← sum_sub_distrib] at ht ⊢
  refine Eq.trans ?_ ht
  apply sum_congr rfl
  intro t _
  have hs : Route.carries G a t .source ↔ active turn h z (src t) := by
    simp [Route.carries,System.port,G,grammar,a]
  have hn : source h (src t) → ¬ active turn h z (src t) := by
    rintro h₀ ⟨_,_,hp⟩
    exact hp.1.ne h₀.1
  have hb : Route.onward G a t → source h (src t) ∨ active turn h z (src t) :=
    fun ht => ((branching turn h z hturn t).1 ht).imp_right hs.mp
  unfold verifies Route.starts Route.endsAt
  dsimp only [G,a] at hs hb ⊢
  rw [hs]
  by_cases ho : Route.onward (grammar P X δ H D W) (active turn h z) t
  · rcases hb ho with h₁|h₁
    · simp [ho,h₁,hn h₁]
    simp [ho,h₁,mt hn (not_not.mpr h₁)]
  by_cases h₁ : source h (src t)
  · simp [ho,h₁,hn h₁]
  simp [ho,h₁]

theorem verifier (hturn : Tracks W turn) (f g : Tuple P X δ H D W → ℝ)
    (hf : ∀ s, active turn h z s → Conserved (grammar P X δ H D W) s f)
    (hg : ∀ s, active turn h z s → Conserved (grammar P X δ H D W) s g)
    (hv : ∀ t, verifies turn h z t → f t = g t) :
    (∑ t with source h (src t), f t) = ∑ t with source h (src t), g t := by
  rw [transport turn h z hturn f hf,transport turn h z hturn g hg]
  exact sum_congr rfl fun t ht => hv t (mem_filter.mp ht).2

section Physical
omit [Fintype S] [Fintype A] [Fintype B]

/-- At the limit of the available turns an aligned threshold must
already have been resolved. -/
private theorem before_limit {r e v : ℕ} (he : e ≤ h) (hv : 2^e ∣ v) (hz : 2^(h-r) ∣ z)
    (hl : v < z) (hu : z < v + 2^e) : h-e < r := by
  by_contra! hle
  have hs : 2^e ∣ z := dvd_trans (Nat.pow_dvd_pow 2 (by omega : e ≤ h-r)) hz
  have := Nat.le_of_dvd (by omega : 0 < z-v) (Nat.dvd_sub hs hv)
  omega

theorem pending_depth {e : ℕ} {b : B} {d : ℕ} (hz : 2^(h-d) ∣ z)
    (hp : pending turn h z e b) : h-e < d :=
  before_limit h z hp.1.le (dvd_mul_left _ _) hz hp.2.2.1 hp.2.2.2

private theorem child_pending {e : ℕ} {b v : B} {bit : Bool}
    (he : e+1 ≤ h) (hz : 2^(h-k) ∣ z) (hv : turn v = Turns.descend (turn b) bit)
    (hl : start turn h (e+1) b + bit.toNat*2^e < z)
    (hu : z < start turn h (e+1) b + bit.toNat*2^e + 2^e) :
    pending turn h z e v := by
  have hd : 2^e ∣ start turn h (e+1) b + bit.toNat*2^e :=
    dvd_add (dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ e)) (dvd_mul_left _ _)) (dvd_mul_left _ _)
  have hk := (before_limit h z (Nat.le_of_succ_le he) hd hz hl hu).le
  refine ⟨he,hk,?_⟩
  rw [child_start turn h he hk hv]
  exact ⟨hl,hu⟩

private def chooseCut (e l j u a z : ℕ) :=
  if z ≤ a then l else if a + 2^e ≤ z then u else j

private theorem terminal_node {e l j u : ℕ} {L R : Marks.Tree} {b : B}
    (he : e+1 ≤ h) (hz : 2^(h-k) ∣ z)
    (hl : start turn h (e+1) b < z → z < start turn h (e+1) b + 2^e → L = .gap ∧ l = j)
    (hr : start turn h (e+1) b + 2^e < z → z < start turn h (e+1) b + 2^(e+1) → R = .gap) :
    (Marks.Tree.node j L R).locate (k - (h-(e+1))) (e+1) l u (start turn h (e+1) b) z =
      chooseCut (e+1) l j u (start turn h (e+1) b) z := by
  generalize hd : k - (h-(e+1)) = d
  cases d with
  | zero =>
    rw [Marks.Tree.locate,chooseCut]
    split_ifs with hb hu
    · rfl
    · rfl
    have := before_limit h z he (dvd_mul_left _ _) hz (lt_of_not_ge hb) (lt_of_not_ge hu)
    omega
    simp
  | succ d =>
    rw [Marks.Tree.locate,chooseCut]
    split_ifs with hb hu hm hlt
    · rfl
    · rfl
    · rfl
    · obtain ⟨hL,hj⟩ := hl (lt_of_not_ge hb) hlt
      rw [hL,Marks.Tree.locate,hj]
    rw [hr (by omega) (lt_of_not_ge hu),Marks.Tree.locate]

def origin (s : Decorated.State n H D S B) : ℕ :=
  s.2.elim 0 (start turn h s.1.level.val)

/-- The half-open physical boundary read directly from the tuple.
The split of a unary node is the endpoint adjoining its missing child. -/
def cut (t : Tuple P X δ H D W) : ℕ :=
  let s := (src t).1
  let j := match Ordinary.move (base t) with
    | .left => s.hi.val+1
    | .right => s.lo.val
    | .take i _ => i.val+1
    | .stop => s.lo.val
  chooseCut s.level.val s.lo.val j (s.hi.val+1) (origin turn h (src t)) z

private theorem cut_leaf (l j u a d : ℕ) :
    Marks.Tree.leaf.locate d 0 l u a z = chooseCut 0 l j u a z := by
  rw [Marks.Tree.locate,chooseCut,pow_zero]
  split_ifs <;> first | rfl | omega

/-- At the verifier the result of the rank search on an actual
derivation can be read from its top tuple alone. -/
theorem verified_cut (hturn : Tracks W turn) (hz : 2^(h-k) ∣ z)
    {s : Decorated.State n H D S B} {Y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s Y) (hv : verifies turn h z Y.top) :
    (Ordinary.erase (forget Y)).locate (k - (h-s.1.level.val)) s.1.level.val
      s.1.lo.val (s.1.hi.val+1) (origin turn h s) z = cut turn h z Y.top := by
  cases hy with
  | leaf t he =>
    obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q kids = .leaf at he
    dsimp only at ht
    cases kids <;> try contradiction
    cases ht with
    | stop h0 =>
      simp only [Ordinary.erase,forget,Flow.Tree.top,grammar,cut,src,base,
        Ordinary.src,Ordinary.move,h0]
      exact cut_leaf _ _ _ _ _ _
  | unary t he hy =>
    obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q kids = .unary _ at he
    dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
    dsimp only at ht
    cases kids <;> try contradiction
    cases ht with
    | step i a v h0 =>
      simp only [Ordinary.erase,forget,Flow.Tree.top,grammar,cut,src,base,
        Ordinary.src,Ordinary.move,h0]
      exact cut_leaf _ _ _ _ _ _
    | left v hh =>
      cases ex with
      | @left _ b p ok =>
        simp [verifies,Route.onward,Route.carries,System.port,grammar,Decorated.kids,pair,
          Ordinary.kids,Ordinary.src,active,source,Flow.Tree.top,hh] at hv
        simp only [Ordinary.erase,forget,Flow.Tree.top,grammar,cut,src,base,
          Ordinary.src,Ordinary.move,origin,Option.elim_some,hh]
        have hl := (hturn _ _ _ _ _ _ _ ok).1 p rfl
        have hle := hv.1.elim Eq.le fun h' => h'.1.le
        refine terminal_node turn h z hle hz ?_ (fun _ _ => rfl)
        intro h₁ h₂
        exact (hv.2 (child_pending turn h z hle hz hl
          (by simpa using h₁) (by simpa using h₂))).elim
    | right v hh =>
      cases ex with
      | @right _ b p ok =>
        simp [verifies,Route.onward,Route.carries,System.port,grammar,Decorated.kids,pair,
          Ordinary.kids,Ordinary.src,active,source,Flow.Tree.top,hh] at hv
        simp only [Ordinary.erase,forget,Flow.Tree.top,grammar,cut,src,base,
          Ordinary.src,Ordinary.move,origin,Option.elim_some,hh]
        have hr := (hturn _ _ _ _ _ _ _ ok).2 p rfl
        have hle := hv.1.elim Eq.le fun h' => h'.1.le
        refine terminal_node turn h z hle hz (fun _ _ => ⟨rfl,rfl⟩) ?_
        intro h₁ h₂
        exact (hv.2 (child_pending turn h z hle hz hr
          (by simpa using h₁) (by simp only [Bool.toNat_true,one_mul]; rw [pow_succ] at h₂; omega))).elim
  | split t he hy hy' =>
    obtain ⟨⟨⟨⟨s,m,kids⟩,ht⟩,b,p,q⟩,ex⟩ := t
    change pair p q kids = .split _ _ at he
    dsimp only [Ordinary.src,Ordinary.move,Ordinary.kids] at ex
    dsimp only at ht
    cases kids <;> try contradiction
    cases ht with
    | split i a v u hh hu =>
      cases ex with
      | @split _ _ _ _ b p q ok =>
        simp [verifies,Route.onward,Route.carries,System.port,grammar,Decorated.kids,pair,
          Ordinary.kids,Ordinary.src,active,source,Flow.Tree.top,hh,hu] at hv
        simp only [Ordinary.erase,forget,Flow.Tree.top,grammar,cut,src,base,
          Ordinary.src,Ordinary.move,origin,Option.elim_some,hh]
        obtain ⟨hl,hr⟩ := hturn _ _ _ _ _ _ _ ok
        have hle := hv.1.elim Eq.le fun h' => h'.1.le
        refine terminal_node turn h z hle hz ?_ ?_
        · intro h₁ h₂
          exact (hv.2.1 (child_pending turn h z hle hz (hl p rfl)
            (by simpa using h₁) (by simpa using h₂))).elim
        intro h₁ h₂
        exact (hv.2.2 (child_pending turn h z hle hz (hr q rfl)
          (by simpa using h₁) (by simp only [Bool.toNat_true,one_mul]; rw [pow_succ] at h₂; omega))).elim

theorem mark_aligned (M : Marks.Block) (hw : M.width = 2^h) {d : ℕ} (hd : d ≤ k) (ν : ℕ) :
    2^(h-k) ∣ M.threshold (2^d) ν - M.origin :=
  dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left hd h)) (M.threshold_aligned hw d ν)

/-- Restore the absolute rank origin of the source. When the erased
subtree has the stated ranks, the tuple gives the exact physical cut. -/
theorem verified_boundary (hturn : Tracks W turn) (hz : 2^(h-k) ∣ z)
    {s : Decorated.State n H D S B} {Y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s Y) (hv : verifies turn h z Y.top)
    {r : ℕ → ℕ} (a : ℕ)
    (hr : Marks.Tree.Valid r (Ordinary.erase (forget Y)) s.1.level.val s.1.lo.val
      (s.1.hi.val+1) (a + origin turn h s)) :
    cut turn h z Y.top = Marks.boundary r s.1.lo.val (a+z) (s.1.hi.val+1) := by
  have he : s.1.level.val ≤ h := by
    have hh := hv.1
    have ht : src Y.top = s := hy.top
    rw [ht] at hh
    rcases hh with hh|⟨b,_,hp⟩
    · exact hh.1.le
    exact hp.1.le
  rw [← verified_cut turn h z hturn hz hy hv,← IntervalSums.Route.locate_shift _ _ _ _ _ _ a z]
  apply hr.locate_eq
  rw [Nat.add_sub_add_left]
  refine Nat.dvd_sub (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hz) ?_
  refine dvd_trans (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) ?_
  unfold origin
  cases s.2
  · exact dvd_zero _
  exact dvd_mul_left _ _

def threshold (h d ν : ℕ) := Marks.ceilDiv (ν * 2^h) (2^d)

/-- In canonical coordinates this is the mark of the full source block,
even if the threshold crosses several skipped ranks. The suffix is the
only information needed about the path above the verifier. -/
theorem verified_mark (hturn : Tracks W turn)
    {s : Decorated.State n H D S B} {Y : Flow.Tree (Tuple P X δ H D W)}
    (hy : (grammar P X δ H D W).Valid s Y)
    {R : RankData n H} {j : ℕ}
    (hc : R.Canonical (Ordinary.erase (forget Y)) s.1.level.val j s.1.lo.val (s.1.hi.val+1))
    (ht : ∀ b, s.2 = some b → turn b = Turns.memory k j)
    {d ν : ℕ} (hd : d ≤ k) (hν : ν ≤ 2^d)
    (hv : verifies turn h (threshold h d ν) Y.top) :
    cut turn h (threshold h d ν) Y.top =
      (R.block h (j / 2^(h-s.1.level.val))).mark (2^d) ν := by
  let e := s.1.level.val
  let Δ := h-e
  let M := R.block h (j / 2^Δ)
  let v := threshold h d ν
  have hcarr : source h s ∨ active turn h v s := by
    have ht' : src Y.top = s := hy.top
    rw [← ht']
    exact hv.1
  have he : e ≤ h ∧ Δ ≤ k ∧ origin turn h s ≤ v ∧ v ≤ origin turn h s + 2^e := by
    rcases hcarr with hs|⟨b,hb,hp⟩
    · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs.2
      have hh : e = h := hs.1
      have ho : origin turn h s = 0 := by
        simp [origin,hb,start,hs.1,offset,Nat.mod_one]
      rw [ho,zero_add,hh]
      exact ⟨le_rfl,by simp [Δ,hh],Nat.zero_le _,
        (Marks.ceilDiv_le_iff (Nat.two_pow_pos d)).mpr (Nat.mul_le_mul_right _ hν)⟩
    refine ⟨hp.1.le,hp.2.1,?_⟩
    rw [origin,hb,Option.elim_some]
    exact ⟨hp.2.2.1.le,hp.2.2.2.le⟩
  have ho : M.origin + origin turn h s = j * 2^e := by
    have hsome : s.2.isSome := hcarr.elim And.right (fun ⟨_,hb,_⟩ => by simp [hb])
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hsome
    have hb' : origin turn h s = offset e Δ j := by
      rw [origin,hb,Option.elim_some,start,ht b hb,offset,Turns.suffix he.2.1]
      rfl
    rw [hb',offset]
    change (R.block h (j / 2^Δ)).origin + _ = _
    rw [R.block_origin,show 2^h = 2^e * 2^Δ by rw [← pow_add,Nat.add_sub_of_le he.1]]
    have hm := congrArg (· * 2^e) (Nat.mod_add_div j (2^Δ))
    simp only [Nat.add_mul] at hm
    rw [← hm]
    ring
  have hw : M.width = 2^h := R.block_width _ _
  have hm : M.threshold (2^d) ν = M.origin + v := by rw [Marks.Block.threshold,hw]; rfl
  have halign : 2^(h-k) ∣ v := by
    simpa only [hm,Nat.add_sub_cancel_left] using mark_aligned h M hw hd ν
  have hcut := verified_boundary turn h v hturn halign hy hv M.origin
    (r := R.rankFn) (by rw [ho]; exact hc.valid)
  have hlo : s.1.lo.val < s.1.hi.val+1 :=
    Nat.lt_succ_of_le (Ordinary.node_rectangle (forget_valid hy)).1
  have hb := boundary_inside R hc hlo Δ (z := M.origin+v) (by
    change j*2^e ≤ _ ∧ _ ≤ j*2^e + 2^e
    rw [← ho]
    omega)
  have heq : s.1.level.val + Δ = h := Nat.add_sub_of_le he.1
  rw [heq] at hb
  change _ = M.mark (2^d) ν
  rw [Marks.Block.mark,hm]
  exact hcut.trans hb.symm

end Physical
end
end IntervalSums.Comparison.Pivot.Band.MarkRoute
