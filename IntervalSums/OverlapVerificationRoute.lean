/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OverlapVerificationGrid
public import IntervalSums.MarkRoute

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The verification budget on either child of a rank split

Only strictly interior thresholds continue. The strict lower boundary
and dyadic resolution save the extra endpoint in the general pending
list estimate. Thus every such request fits the chosen verification
allocation, and the same transcript restricts to either child.
At a canonical verifier the name and the coordinate determine the raw
number. Conversely, testing all the retained replies at their original
terminal cuts determines the unique replayable source record.
-/
namespace IntervalSums.Comparison.Pivot.Band.MarkRoute
open Classical Finset Packets
noncomputable section

variable {B : Type} {L : ℕ} (turn : B → Fin (2^L)) (h a : ℕ) {e : ℕ}

/-- Include every pivot at the start of the route. Below the start use
exactly the strict test of the original verifier. -/
def verificationSet (e : ℕ) (b : B) : Finset (Fin (perfect a).size) :=
  univ.filter fun i => e = h ∨ pending turn h
    (threshold h a ((perfect a).orderAt 0 i + 1)) e b

@[simp] theorem verification_start (b : B) :
    verificationSet turn h a h b = univ := by
  simp [verificationSet]

theorem verification_mem (he : e < h) (b : B) (i : Fin (perfect a).size) :
    i ∈ verificationSet turn h a e b ↔
      pending turn h (threshold h a ((perfect a).orderAt 0 i + 1)) e b := by
  simp [verificationSet,he.ne]

theorem verification_subset (he : e < h) {b v : B} {bit : Bool}
    (hv : turn v = Turns.descend (turn b) bit) :
    verificationSet turn h a e v ⊆ verificationSet turn h a (e+1) b := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,pending_parent turn h _ hv
    ((verification_mem turn h a he v i).mp hi)⟩

theorem verification_disjoint (he : e < h) {b v u : B}
    (hv : turn v = Turns.descend (turn b) false)
    (hu : turn u = Turns.descend (turn b) true) :
    Disjoint (verificationSet turn h a e v) (verificationSet turn h a e u) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact pending_disjoint turn h _ hv hu ((verification_mem turn h a he v i).mp hi)
    ((verification_mem turn h a he u i).mp hj)

private theorem interior (he : e ≤ h) (j ν : ℕ)
    (hl : j * 2^e < threshold h a ν) (hu : threshold h a ν < j * 2^e + 2^e) :
    j * (2^a / 2^(h-e)) < ν ∧ ν < (j+1) * (2^a / 2^(h-e)) := by
  have hp := Nat.two_pow_pos a
  have lo : 2^a * (j * 2^e) < ν * 2^h :=
    lt_of_not_ge fun hle => hl.not_ge ((Marks.ceilDiv_le_iff hp).mpr hle)
  have hi : ν * 2^h < 2^a * ((j+1) * 2^e) := by
    rw [Nat.succ_mul]
    exact lt_of_le_of_lt ((Marks.ceilDiv_le_iff hp).mp (le_refl (threshold h a ν)))
      (Nat.mul_lt_mul_of_pos_left hu hp)
  rw [← Nat.pow_sub_mul_pow 2 he,← Nat.mul_assoc,← Nat.mul_assoc,
    Nat.mul_comm (2^a) j] at lo
  rw [← Nat.pow_sub_mul_pow 2 he,← Nat.mul_assoc,← Nat.mul_assoc,
    Nat.mul_comm (2^a) (j+1)] at hi
  have lo' := Nat.lt_of_mul_lt_mul_right lo
  have hi' := Nat.lt_of_mul_lt_mul_right hi
  have hd : h-e < a := by
    by_contra! hda
    rw [← Nat.pow_sub_mul_pow 2 hda,← Nat.mul_assoc] at lo' hi'
    have h₁ := Nat.lt_of_mul_lt_mul_right lo'
    have h₂ := Nat.lt_of_mul_lt_mul_right hi'
    omega
  have heq := (Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hd.le)).symm
  rw [heq,← Nat.mul_assoc] at lo' hi'
  exact ⟨Nat.lt_of_mul_lt_mul_right lo',Nat.lt_of_mul_lt_mul_right hi'⟩

theorem verification_card (b : B) :
    (verificationSet turn h a e b).card ≤ 2^a / 2^(h-e) - 1 := by
  by_cases hh : e = h
  · subst e
    simp [perfect_size]
  let q := 2^a / 2^(h-e)
  let j := (turn b).val % 2^(h-e)
  refine le_trans (card_le_card_of_injOn (t := Ico (j*q+1) ((j+1)*q))
    (fun i => (rankEquiv (perfect a) i).val + 1) ?_ ?_) ?_
  · intro i hi
    change i ∈ verificationSet turn h a e b at hi
    have hp := (mem_filter.mp hi).2.resolve_left hh
    change (perfect a).orderAt 0 i + 1 ∈ Ico (j*q+1) ((j+1)*q)
    exact mem_Ico.mpr (interior h a hp.1.le j ((perfect a).orderAt 0 i + 1)
      hp.2.2.1 hp.2.2.2)
  · intro i _ k _ he
    exact (rankEquiv (perfect a)).injective (Fin.ext (Nat.add_right_cancel he))
  rw [Nat.card_Ico,Nat.succ_mul]
  change j*q + q - (j*q+1) ≤ q-1
  omega

end
end IntervalSums.Comparison.Pivot.Band.MarkRoute

namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Anchor.Subdivision Anchor.Subdivision.Witness Comparison
  Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute
noncomputable section

set_option synthInstance.maxSize 2048

variable {m P k e L : ℕ} {B : Type} (turn : B → Fin (2^L)) (h : ℕ)

theorem route_room (b : B) :
    (verificationSet turn h (m-k/2) e b).card ≤ ((family m).verify k (h-e)).selected :=
  (MarkRoute.verification_card turn h (m-k/2) b).trans (Nat.sub_le _ _)

theorem route_empty (b : B) (hd : m-k/2 ≤ h-e) :
    verificationSet turn h (m-k/2) e b = ∅ := by
  apply card_eq_zero.mp
  have hc := MarkRoute.verification_card (e := e) turn h (m-k/2) b
  have hs : 2^(m-k/2) / 2^(h-e) ≤ 1 :=
    (Nat.div_le_div_right (Nat.pow_le_pow_right (by decide : 0 < 2) hd)).trans
      (Nat.div_self (Nat.two_pow_pos _)).le
  omega

variable {Ω : Type} (H : PhysicalHeader) {z : Ω → ℕ → ℝ} {g : Ω → ℝ}
    (W : ∀ ω, Witness (z ω) (D P k) (m-k/2) H.d H.f
      (perfect (m-k/2)).size (g ω) H.c)
    (hz : ∀ ω, Monotone (z ω))
    (seed : Seed (U P k) (pos_U P k))
    {R : Type} [Fintype R] (α u : R → ℝ)

abbrev RoutedTrace (m P k e : ℕ) (b : B) :=
  Verification ((family m).verify k (h-e)) H P k (verificationSet turn h (m-k/2) e b)

/-- Descend according to the actual turn, even for a unary right child.
When the turn depth exceeds the available resolution, the request is
empty by `route_empty`. -/
theorem inspect_route {b v : B} {bit : Bool}
    (he : e < h) (hd : h-e ≤ m-k/2) (hv : turn v = Turns.descend (turn b) bit)
    (x : RoutedTrace turn h H m P k (e+1) b) (y : RoutedTrace turn h H m P k e v)
    (ω : Ω)
    (hx : (inspect ((family m).verify k (h-(e+1))) H W hz seed α u
      (verify_pos (by omega)) (route_room turn h b) x).weight ω ≠ 0) :
    (inspect ((family m).verify k (h-e)) H W hz seed α u
      (verify_pos hd) (route_room turn h v) y).weight ω =
        if EdgeTrace.Child (verification_subset turn h (m-k/2) he hv) x y then 1 else 0 :=
  inspect_child _ _ H W hz seed α u (verify_pos hd) (route_room turn h v)
    (verify_pos (by omega)) (route_room turn h b)
    (verification_subset turn h (m-k/2) he hv) x y ω hx

end
end IntervalSums.Upper.NamedKey.GridFit

namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Flow Decorated
noncomputable section

set_option synthInstance.maxSize 2048

variable {a D d f U s b : ℕ} {hU : 0 < U} {c : Cell}
    {n H E k : ℕ} {A S Y Z B : Type} {P : Instance n A S Y Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : Rules B}
    {turn : B → Fin (2^k)} {h : ℕ} {T : ℕ → ℝ}
    {i : Fin (perfect a).size} {M : Marks.Block} {v : Tuple P X δ H E R}
    {l : B}

theorem CanonicalSite.mark_mem (L : CanonicalSite turn h i M v)
    (hl : (src v).2 = some l) :
    i ∈ MarkRoute.verificationSet turn h a (src v).1.level.val l := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases L.1.1 with h₀ | ⟨l',hl',hp⟩
  · exact Or.inl h₀.1
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact Or.inr hp

/-- At the terminal tuple the observation supplies the physical name,
the raw number at the canonical cut, and every answer at the mark. -/
theorem CanonicalSite.trace_check (L : CanonicalSite turn h i M v)
    (ht : MarkRoute.Tracks R turn) (ha : a ≤ k) (hl : (src v).2 = some l)
    {g : ℝ} (W : Witness (coords M a T) D a d f (perfect a).size g c)
    (hz : Monotone (coords M a T)) {I : Type} [Fintype I] (α r : I → ℝ)
    (t : Seed U hU) (F : Scale (perfect a) (perfect a).size a b s)
    (hk : (MarkRoute.verificationSet turn h a (src v).1.level.val l).card ≤ s)
    (w : EdgeTrace a D d f U s b c (MarkRoute.verificationSet turn h a (src v).1.level.val l))
    (hw : W.earlyWeight hz (traceObservation α r t F hk w) (W.reply hz α r t) ≠ 0) :
    let name := (profile a D d f c).name (admitPaths a D d f c) _ w.1 i
    let raw := name.readRaw c d (T (MarkRoute.cut turn h (rankTest a h i) v))
    name = W.leaf hz i ∧ raw = W.value hz i ∧
      ∀ j u q y, w.2.val ((i,j),u) = some (q,y) → y = truthful t raw q := by
  rw [W.trace_weight hz α r t F hk] at hw
  have he : W.edgeTrace hz α r t F hk = w := by
    by_contra hn
    exact hw (if_neg hn)
  dsimp only
  rw [← he,L.coordinate T ht ha]
  have hi := (perfect a).subset_kept _ (L.mark_mem hl)
  exact ⟨W.retained_eq hz hi,W.read_raw hz hi,W.trace_truthful hz α r t F hk i hi⟩

end
end IntervalSums.Anchor.Subdivision.Witness

namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison Comparison.Pivot Comparison.Pivot.Band
  Comparison.Adaptive Flow.Transcript
noncomputable section

set_option synthInstance.maxSize 2048

variable {a D d f U s b : ℕ} {hU : 0 < U} {c : Cell}
    {z : ℕ → ℝ} {g : ℝ} (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {I : Type} [Fintype I] (α r : I → ℝ) (t : Seed U hU)
    (F : Scale (perfect a) (perfect a).size a b s)
    (hs : (univ : Finset (Fin (perfect a).size)).card ≤ s)

theorem EdgeTrace.Child.trans {s' b' s'' b'' : ℕ}
    {K J M : Finset (Fin (perfect a).size)} {kj : K ⊆ J} {jm : J ⊆ M}
    {x : EdgeTrace a D d f U s b c M} {y : EdgeTrace a D d f U s' b' c J}
    {z : EdgeTrace a D d f U s'' b'' c K} (h : Child jm x y) (k : Child kj y z) :
    Child (Subset.trans kj jm) x z := by
  constructor
  · rw [← k.1,← h.1]
    rfl
  rw [← k.2,← h.2,Stable.restrict_comp kj]

/-- Replay the source at its original walk budget. Visibility of the
record by itself would allow gaps at genuinely requested probes. -/
def EdgeTrace.sourceAnswers (x : EdgeTrace a D d f U s b c univ) : Answers a U :=
  fun i => (x.2.val (Stable.address i)).elim 0 Prod.snd

def EdgeTrace.Replays (x : EdgeTrace a D d f U s b c univ) : Prop :=
  x.2.val = CrossBudget.stableRecord t (full_scale a) (full_cap a)
    (policy α r a D d f c univ x.1) x.sourceAnswers

theorem trace_start_record :
    (W.edgeTrace hz α r t F hs).2.val = W.sourceEntry hz α r t (W.reply hz α r t) := by
  rw [W.trace_stable hz α r t F hs]
  apply Stable.restrict_id
  simp [Stable.Confined,kept_univ]

theorem trace_replay : (W.edgeTrace hz α r t F hs).Replays α r t := by
  have he : (W.edgeTrace hz α r t F hs).sourceAnswers = W.reply hz α r t := by
    funext l
    rw [EdgeTrace.sourceAnswers,W.trace_start_record hz α r t F hs,
      sourceEntry,Stable.extend_address]
    have hp : W.padded hz α r t (W.reply hz α r t) l =
        some (W.probes hz α r t (W.reply hz α r t) l,W.reply hz α r t l) :=
      if_pos (mem_univ l)
    cases hq : W.probes hz α r t (W.reply hz α r t) l with
    | none =>
      have hz₀ := W.reply_at hz α r t l
      rw [hq] at hz₀
      simp [Padding.strip,hp,hq,hz₀]
    | some q => simp [Padding.strip,hp,hq]
  rw [EdgeTrace.Replays,he,W.trace_start_record hz α r t F hs]
  rfl

/-- At each pivot one may use a different restricted trace. Together
the checks characterize the honest full observation. No hypothesis on
the weight of any of the restricted observations is needed. -/
theorem trace_iff_checked (x : EdgeTrace a D d f U s b c univ)
    (hx : x.1 = W.full hz) (hr : x.Replays α r t)
    {s' b' : Fin (perfect a).size → ℕ}
    {K : Fin (perfect a).size → Finset (Fin (perfect a).size)}
    (y : ∀ i, EdgeTrace a D d f U (s' i) (b' i) c (K i))
    (hk : ∀ i, i ∈ (perfect a).kept (K i))
    (hy : ∀ i, EdgeTrace.Child (subset_univ (K i)) x (y i)) :
    W.earlyWeight hz (traceObservation α r t F hs x) (W.reply hz α r t) = 1 ↔
      ∀ i j u q v, (y i).2.val ((i,j),u) = some (q,v) →
        v = truthful t (((profile a D d f c).name (admitPaths a D d f c) (K i)
          (y i).1 i).readRaw c d (z ((perfect a).orderAt 0 i))) q := by
  have hn (i) : (y i).1 = W.partialData hz (K i) := by rw [← (hy i).1,hx]; rfl
  have he (i j u) : (y i).2.val ((i,j),u) = x.2.val ((i,j),u) := by
    rw [← (hy i).2,Stable.restrict,Stable.mask,if_pos (hk i)]
  have hv (i) : ((profile a D d f c).name (admitPaths a D d f c) (K i)
      (y i).1 i).readRaw c d (z ((perfect a).orderAt 0 i)) = W.value hz i := by
    rw [hn i]
    exact W.read_raw hz (hk i)
  rw [W.trace_weight hz α r t F hs x]
  simp only [he,hv,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · rintro rfl i j u q v he
    have hi := (perfect a).subset_kept univ (mem_univ i)
    have h := W.trace_truthful hz α r t F hs i hi j u q v he
    change v = truthful t ((W.retained hz univ i).readRaw c d (z ((perfect a).orderAt 0 i))) q at h
    rwa [W.read_raw hz hi] at h
  intro hc
  rw [EdgeTrace.Replays,hx] at hr
  change x.2.val = W.sourceEntry hz α r t x.sourceAnswers at hr
  have heq : x.sourceAnswers = W.reply hz α r t := by
    apply (W.reply_iff hz α r t _).mpr
    rintro ⟨⟨i,j⟩,u⟩
    let l : ProbeSlot a U := ((i,j),u)
    have hp : W.padded hz α r t x.sourceAnswers l =
        some (W.probes hz α r t x.sourceAnswers l,x.sourceAnswers l) := if_pos (mem_univ l)
    have he' := congrFun hr (Stable.address l)
    rw [sourceEntry,Stable.extend_address] at he'
    change x.sourceAnswers l = (W.probes hz α r t x.sourceAnswers l).elim 0 (truthful t (W.value hz i))
    cases hq : W.probes hz α r t x.sourceAnswers l with
    | none =>
      rw [EdgeTrace.sourceAnswers,he']
      simp [Padding.strip,hp,hq]
    | some q =>
      apply hc i j.val u q _
      change x.2.val (Stable.address l) = _
      rw [he']
      simp [Padding.strip,hp,hq]
  refine Prod.ext hx.symm (Subtype.ext ?_)
  rw [W.trace_start_record hz α r t F hs,hr,heq]

open Decorated

/-- At the original verifier sites this gives a test for the full
observation using just the declared source descriptor, replay of the
record, and local checks at the physical cuts. -/
theorem trace_iff_terminal {n H E k : ℕ} {A S Y Z B : Type} {P : Instance n A S Y Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {R : Rules B}
    {turn : B → Fin (2^k)} {h : ℕ} {T : ℕ → ℝ} {M : Marks.Block}
    (ht : MarkRoute.Tracks R turn) (ha : a ≤ k)
    (V : Fin (perfect a).size → Tuple P X δ H E R)
    (site : ∀ i, CanonicalSite turn h i M (V i))
    (l : Fin (perfect a).size → B) (hl : ∀ i, (src (V i)).2 = some (l i))
    (W : Witness (coords M a T) D a d f (perfect a).size g c)
    (hz : Monotone (coords M a T)) (x : EdgeTrace a D d f U s b c univ)
    {s' b' : Fin (perfect a).size → ℕ}
    (y : ∀ i, EdgeTrace a D d f U (s' i) (b' i) c
      (MarkRoute.verificationSet turn h a (src (V i)).1.level.val (l i)))
    (hy : ∀ i, EdgeTrace.Child (subset_univ _) x (y i)) :
    W.earlyWeight hz (traceObservation α r t F hs x) (W.reply hz α r t) = 1 ↔
      x.1 = W.full hz ∧ x.Replays α r t ∧
      ∀ i j u q v, (y i).2.val ((i,j),u) = some (q,v) →
        v = truthful t (((profile a D d f c).name (admitPaths a D d f c) _
          (y i).1 i).readRaw c d (T (MarkRoute.cut turn h (rankTest a h i) (V i)))) q := by
  simp_rw [fun i => (site i).coordinate T ht ha]
  have hk (i) := (perfect a).subset_kept _ ((site i).mark_mem (hl i))
  constructor
  · intro hm
    have he : W.edgeTrace hz α r t F hs = x := by
      by_contra hn
      rw [W.trace_weight hz α r t F hs x,if_neg hn] at hm
      exact zero_ne_one hm
    have hx : x.1 = W.full hz := by rw [← he]; rfl
    have hr : x.Replays α r t := he ▸ W.trace_replay hz α r t F hs
    exact ⟨hx,hr,(W.trace_iff_checked hz α r t F hs x hx hr y hk hy).mp hm⟩
  rintro ⟨hx,hr,hc⟩
  exact (W.trace_iff_checked hz α r t F hs x hx hr y hk hy).mpr hc

/-- If the restrictions are themselves observed, their names determine
the full descriptor as well. A replayable candidate is accepted exactly
when every one of its verifying occurrences is accepted. -/
theorem trace_iff_children (x : EdgeTrace a D d f U s b c univ)
    {s' b' : Fin (perfect a).size → ℕ}
    (G : ∀ i, Scale (perfect a) (perfect a).size a (b' i) (s' i))
    {K : Fin (perfect a).size → Finset (Fin (perfect a).size)}
    (hsize : ∀ i, (K i).card ≤ s' i)
    (y : ∀ i, EdgeTrace a D d f U (s' i) (b' i) c (K i))
    (hk : ∀ i, i ∈ (perfect a).kept (K i))
    (hy : ∀ i, EdgeTrace.Child (subset_univ (K i)) x (y i)) :
    W.earlyWeight hz (traceObservation α r t F hs x) (W.reply hz α r t) = 1 ↔
      x.Replays α r t ∧ ∀ i,
        W.earlyWeight hz (traceObservation α r t (G i) (hsize i) (y i))
          (W.reply hz α r t) = 1 := by
  constructor
  · intro hm
    have he : W.edgeTrace hz α r t F hs = x := by
      by_contra hn
      rw [W.trace_weight hz α r t F hs x,if_neg hn] at hm
      exact zero_ne_one hm
    refine ⟨he ▸ W.trace_replay hz α r t F hs,fun i => ?_⟩
    rw [W.trace_child_weight hz α r t (G i) F (hsize i) hs (subset_univ (K i))
      x (y i) (hm.trans_ne one_ne_zero),if_pos (hy i)]
  rintro ⟨hr,hm⟩
  have he (i) : W.edgeTrace hz α r t (G i) (hsize i) = y i := by
    by_contra hn
    have hi := hm i
    rw [W.trace_weight hz α r t (G i) (hsize i) (y i),if_neg hn] at hi
    exact zero_ne_one hi
  have hx : x.1 = W.full hz := by
    apply Subtype.ext
    funext j
    have hc := (hy j.val).1
    rw [← he j.val] at hc
    have h := congrArg (fun u => u.val ⟨j.val,hk j.val⟩) hc
    exact h
  apply (W.trace_iff_checked hz α r t F hs x hx hr y hk hy).mpr
  intro i
  rw [← he i]
  exact W.trace_truthful hz α r t (G i) (hsize i) i (hk i)

end
end IntervalSums.Anchor.Subdivision.Witness
