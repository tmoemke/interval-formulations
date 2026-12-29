/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCounters
public import IntervalSums.MachineCodec

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Coding counter thresholds across levels

For one fixed rank of the most recent event, the adjusted exponents d_t+t
are nondecreasing. Their successive differences cost only their total
increase, plus one delimiter per level. Interleaving one fixed-width
symbol per level also records absence and the offset of a rounded mass.
The decoder recovers these records with an arbitrary suffix, so the same
bound can be added over all event ranks and both reading directions.
-/

namespace IntervalSums.CutCode
open CutCounters Machine

/-- Adjusted exponent and symbol. The symbol is zero for an absent event.
For a present event it is one more than the nonnegative offset. -/
abbrev Row := Nat × Nat

/-- Validity for the bit codec itself. Decoding also makes sense on codes
that do not come from a common event sequence. -/
def Valid (width : Nat) : Nat → List Row → Prop
  | _, [] => True
  | base, r :: rs => base ≤ r.1 ∧ r.2 < 2 ^ width ∧ Valid width r.1 rs

def encode (width : Nat) : Nat → List Row → Tape
  | _, [] => []
  | base, r :: rs =>
    unary (r.1 - base) ++ word width r.2 ++ encode width r.1 rs

def readRows (width : Nat) : Nat → Nat → Tape → List Row × Tape
  | 0, _, x => ([], x)
  | n+1, base, x =>
    let next := base + Machine.count x
    let bits := rest x
    let tail := readRows width n next (bits.drop width)
    ((next, value (bits.take width)) :: tail.1, tail.2)

variable {width base limit : Nat} {rs ss : List Row}

theorem read_encode (h : Valid width base rs) (xs : Tape) :
    readRows width rs.length base (encode width base rs ++ xs) = (rs, xs) := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    rw [Valid] at h
    obtain ⟨hb, hw, hr⟩ := h
    simp only [List.length_cons, encode, List.append_assoc, readRows, count_unary,
      rest_unary, Nat.add_sub_of_le hb, List.take_left' (length_word _ _),
      List.drop_left' (length_word _ _), value_word hw, ih hr]

theorem prefix_injective (hr : Valid width base rs) (hs : Valid width base ss)
    (hlen : rs.length = ss.length) {x y : Tape}
    (h : encode width base rs ++ x = encode width base ss ++ y) :
    rs = ss ∧ x = y := by
  have he := read_encode hr x
  rw [h, hlen, read_encode hs y] at he
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem length_encode_le (hr : Valid width base rs) (hb : base ≤ limit)
    (hlimit : ∀ r ∈ rs, r.1 ≤ limit) :
    (encode width base rs).length + base ≤ limit + rs.length * (width + 1) := by
  induction rs generalizing base with
  | nil => simpa [encode] using hb
  | cons r rs ih =>
    rw [Valid] at hr
    have h := ih hr.2.2 (hlimit r (by simp)) (fun s hs => hlimit s (by simp [hs]))
    simp only [encode, List.length_append, length_word, length_unary, List.length_cons,
      Nat.succ_mul]
    omega

/-- A direct interface for an indexed monotone sequence of adjusted levels. -/
theorem valid_range (r : Nat → Row) (n : Nat) (hb : base ≤ (r 0).1)
    (hs : ∀ t < n, (r t).2 < 2 ^ width)
    (hm : ∀ t, t+1 < n → (r t).1 ≤ (r (t+1)).1) :
    Valid width base ((List.range n).map r) := by
  induction n generalizing base r with
  | zero => simp [Valid]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, Valid]
    refine ⟨hb, hs 0 (by omega), ?_⟩
    cases n with
    | zero => simp [Valid]
    | succ k =>
      apply ih (r ∘ Nat.succ)
      · exact hm 0 (by omega)
      · intro t ht
        exact hs (t+1) (by omega)
      · intro t ht
        exact hm (t+1) (by omega)

/-! ## A fixed rank at one cut -/

/-- In integer mass units the grid stride is 2^d times u and the full
unit of start mass is k*u. Thus the precision parameter is 1/k. -/
def widthOf (k : Nat) := digits (2*k+2)

def gap (total : Nat) (hit : Option Nat) := total - hit.getD 0

def row (k u t total : Nat) (hit : Option Nat) : Row :=
  let g := gap total hit
  (level (k*u) g + t, match hit with
    | none => 0
    | some x => offset (grid k u g) x total + 1)

/-- The cumulative mass through the cut is known to the decoder. -/
def recover (u t total : Nat) (r : Row) : Option Nat :=
  let stride := 2 ^ (r.1 - t) * u
  if r.2 = 0 then none
  else some ((total / stride + 1 - (r.2 - 1)) * stride)

def threshold (k u total : Nat) (hit : Option Nat) :=
  hit.map (fun x => roundUp (grid k u (total-x)) x)

variable {k u m total : Nat} {hit : Option Nat}

theorem recover_row (hu : 0 < u) (hx : hit.getD 0 ≤ total) (k t : Nat) :
    recover u t total (row k u t total hit) = threshold k u total hit := by
  cases hit with
  | none => simp [recover, row, threshold]
  | some x =>
    simp only [recover, row, threshold, gap, Option.getD_some, Option.map_some,
      Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    exact congrArg some (offset_decode (grid_pos k hu (total-x)) hx)

theorem symbol_bound (hk : 0 < k) (hu : 0 < u) (hx : hit.getD 0 ≤ total) (t : Nat) :
    (row k u t total hit).2 < 2 ^ widthOf k := by
  apply Nat.lt_of_le_of_lt _ (Nat.lt_log2_self (n := 2*k+2))
  cases hit with
  | none => exact Nat.zero_le _
  | some x => exact Nat.succ_le_succ (offset_bound hk hu (x := x) (total := total) hx)

theorem adjusted_mono (hk : 0 < k) (hu : 0 < u)
    {t total' : Nat} {hit' : Option Nat} (h : gap total hit ≤ gap total' hit' * 2) :
    (row k u t total hit).1 ≤ (row k u (t+1) total' hit').1 := by
  have := level_adjacent (Nat.mul_pos hk hu) h
  simp only [row]
  omega

theorem adjusted_bound (hk : 0 < k) (hu : 0 < u) (hm : 0 < m)
    (ht : total ≤ 2*m*(k*u)) (t : Nat) (hit : Option Nat) :
    (row k u t total hit).1 ≤ (2*m).log2 + t := by
  have hku := Nat.mul_pos hk hu
  have hg : gap total hit / (k*u) ≤ 2*m :=
    (Nat.div_le_iff_le_mul hku).mpr (by unfold gap; omega)
  apply Nat.add_le_add_right
  apply (Nat.le_log2 (by omega : 2*m ≠ 0)).mpr
  exact Nat.le_trans (Nat.log2_self_le (by omega : max 1 (gap total hit / (k*u)) ≠ 0))
    (by omega)


/-- One rank across levels 0 through h. gapStep follows from nested
events and factor-two smoothing of the prices. -/
structure Rank (k u m h : Nat) where
  totals : Nat → Nat
  hits : Nat → Option Nat
  hit_le : ∀ t ≤ h, (hits t).getD 0 ≤ totals t
  total_le : ∀ t ≤ h, totals t ≤ 2*m*(k*u)
  gapStep : ∀ t < h, gap (totals t) (hits t) ≤ gap (totals (t+1)) (hits (t+1)) * 2

/-- The first term covers the total increase of the adjusted exponent.
The second term covers h+1 delimiters and fixed-width symbols. -/
def rankBits (k m h : Nat) := (2*m).log2 + h + (h+1) * (widthOf k + 1)

namespace Rank
variable {h : Nat} (D : Rank k u m h)

def rows : List Row :=
  (List.range (h+1)).map fun t => row k u t (D.totals t) (D.hits t)

@[simp] theorem length_rows : D.rows.length = h+1 := by simp [rows]

theorem valid (hk : 0 < k) (hu : 0 < u) : Valid (widthOf k) 0 D.rows := by
  refine valid_range _ _ (Nat.zero_le _) ?_ ?_
  · intro t ht
    exact symbol_bound hk hu (D.hit_le t (by omega)) t
  · intro t ht
    exact adjusted_mono hk hu (D.gapStep t (by omega))

def bits := encode (widthOf k) 0 D.rows

theorem length_bits (hk : 0 < k) (hu : 0 < u) (hm : 0 < m) :
    D.bits.length ≤ rankBits k m h := by
  have hb : ∀ r ∈ D.rows, r.1 ≤ (2*m).log2 + h := by
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    have th : t ≤ h := Nat.le_of_lt_succ (List.mem_range.mp ht)
    exact Nat.le_trans (adjusted_bound hk hu hm (D.total_le t th) t _)
      (Nat.add_le_add_left th _)
  simpa only [bits, rankBits, length_rows, Nat.add_zero] using
    length_encode_le (D.valid hk hu) (Nat.zero_le _) hb

theorem read_bits (hk : 0 < k) (hu : 0 < u) (xs : Tape) :
    readRows (widthOf k) (h+1) 0 (D.bits ++ xs) = (D.rows, xs) := by
  simpa only [length_rows] using! read_encode (D.valid hk hu) xs

/-- Different raw positions can deliberately give the same code. The
decoder recovers the rounded thresholds, including the absent case. -/
theorem recover_bits (hk : 0 < k) (hu : 0 < u) (xs : Tape) {t : Nat} (ht : t ≤ h) :
    ((readRows (widthOf k) (h+1) 0 (D.bits ++ xs)).1[t]?).bind
      (recover u t (D.totals t)) = threshold k u (D.totals t) (D.hits t) := by
  rw [D.read_bits hk hu]
  simp only [rows, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le ht),
    Option.map_some, Option.bind_some]
  exact recover_row hu (D.hit_le t ht) _ _

end Rank

/-! ## Packing several ranks in both directions -/

def pack (width : Nat) : List (List Row) → Tape
  | [] => []
  | rs :: bs => encode width 0 rs ++ pack width bs

def unpack (width n : Nat) : Nat → Tape → List (List Row) × Tape
  | 0, x => ([], x)
  | j+1, x =>
    let head := readRows width n 0 x
    let tail := unpack width n j head.2
    (head.1 :: tail.1, tail.2)

variable {n : Nat} {bs cs : List (List Row)}

/-- Once the number of ranks and levels is fixed by the input, no
additional delimiters are needed between consecutive ranks. -/
theorem unpack_pack (h : ∀ rs ∈ bs, rs.length = n ∧ Valid width 0 rs) (xs : Tape) :
    unpack width n bs.length (pack width bs ++ xs) = (bs, xs) := by
  induction bs with
  | nil => rfl
  | cons rs bs ih =>
    obtain ⟨hlen, hv⟩ := h rs (by simp)
    have htail := ih (fun s hs => h s (by simp [hs]))
    have hr := read_encode hv (pack width bs ++ xs)
    rw [hlen] at hr
    simp only [pack, List.append_assoc, List.length_cons, unpack, hr, htail]

theorem pack_prefix_injective
    (hb : ∀ rs ∈ bs, rs.length = n ∧ Valid width 0 rs)
    (hc : ∀ rs ∈ cs, rs.length = n ∧ Valid width 0 rs)
    (hlen : bs.length = cs.length) {x y : Tape}
    (h : pack width bs ++ x = pack width cs ++ y) :
    bs = cs ∧ x = y := by
  have he := unpack_pack hb x
  rw [h, hlen, unpack_pack hc y] at he
  exact ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩

theorem length_pack_le (h : ∀ rs ∈ bs, (encode width 0 rs).length ≤ limit) :
    (pack width bs).length ≤ bs.length * limit := by
  induction bs with
  | nil => simp [pack]
  | cons rs bs ih =>
    have h1 := h rs (by simp)
    have h2 := ih (fun s hs => h s (by simp [hs]))
    rw [pack, List.length_append, List.length_cons, Nat.succ_mul]
    omega

variable {h K : Nat}

/-- All K ranks in each of two directions. -/
def entry (ds : List (Rank k u m h)) := pack (widthOf k) (ds.map Rank.rows)

theorem entry_length (hk : 0 < k) (hu : 0 < u) (hm : 0 < m)
    (ds : List (Rank k u m h)) (hd : ds.length = 2*K) :
    (entry ds).length ≤ 2*K * rankBits k m h := by
  unfold entry
  rw [← hd, ← List.length_map (f := Rank.rows) (as := ds)]
  apply length_pack_le
  intro rs hrs
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hrs
  exact D.length_bits hk hu hm

theorem entry_recover (hk : 0 < k) (hu : 0 < u)
    (ds : List (Rank k u m h)) (hd : ds.length = 2*K) (xs : Tape) :
    unpack (widthOf k) (h+1) (2*K) (entry ds ++ xs) = (ds.map Rank.rows, xs) := by
  unfold entry
  rw [← hd, ← List.length_map (f := Rank.rows) (as := ds)]
  apply unpack_pack
  intro rs hrs
  obtain ⟨D, _, rfl⟩ := List.mem_map.mp hrs
  exact ⟨D.length_rows, D.valid hk hu⟩

/-- Padding with an arbitrary suffix to the common length leaves all
records recoverable. This uses exactly one candidate string length. -/
def fixed (K : Nat) (ds : List (Rank k u m h)) :=
  entry ds ++ List.replicate (2*K * rankBits k m h - (entry ds).length) false

theorem fixed_length (hk : 0 < k) (hu : 0 < u) (hm : 0 < m)
    (ds : List (Rank k u m h)) (hd : ds.length = 2*K) :
    (fixed K ds).length = 2*K * rankBits k m h := by
  rw [fixed, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le (entry_length hk hu hm ds hd)

theorem fixed_injective (hk : 0 < k) (hu : 0 < u)
    {ds es : List (Rank k u m h)} (hd : ds.length = 2*K) (he : es.length = 2*K)
    (hc : fixed K ds = fixed K es) :
    ds.map Rank.rows = es.map Rank.rows := by
  have hr (rs : List (Rank k u m h)) (len : rs.length = 2*K) :
      (unpack (widthOf k) (h+1) (2*K) (fixed K rs)).1 = rs.map Rank.rows := by
    rw [fixed, entry_recover hk hu rs len]
  rw [← hr ds hd, ← hr es he, hc]


/-! ## Enumeration and reading a proposed counter -/

/-- The set of candidate strings is independent of the event sequence. -/
def bitStrings : Nat → List Tape
  | 0 => [[]]
  | n+1 =>
    let ys := bitStrings n
    ys.map (false :: ·) ++ ys.map (true :: ·)

theorem length_bitStrings (n : Nat) : (bitStrings n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitStrings, List.length_append, List.length_map, List.length_map, ih,
      Nat.pow_succ, Nat.mul_two]

theorem mem_bitStrings {xs : Tape} (h : xs.length = n) : xs ∈ bitStrings n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero h
    simp [this, bitStrings]
  | succ n ih =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      have ht := ih (xs := xs) (by simpa using h)
      rw [bitStrings, List.mem_append]
      cases b
      · exact Or.inl (List.mem_map_of_mem ht)
      · exact Or.inr (List.mem_map_of_mem ht)

/-- Decode all strings, leaving duplicates in the list. No consistency
check on proposed descriptors is needed. -/
def candidates (k m h K : Nat) :=
  (bitStrings (2*K * rankBits k m h)).map fun x =>
    (unpack (widthOf k) (h+1) (2*K) x).1

theorem length_candidates (k m h K : Nat) :
    (candidates k m h K).length = 2^(2*K * rankBits k m h) := by
  rw [candidates, List.length_map, length_bitStrings]

theorem rows_mem_candidates (hk : 0 < k) (hu : 0 < u) (hm : 0 < m)
    (ds : List (Rank k u m h)) (hd : ds.length = 2*K) :
    ds.map Rank.rows ∈ candidates k m h K := by
  refine List.mem_map.mpr ⟨fixed K ds, mem_bitStrings (fixed_length hk hu hm ds hd), ?_⟩
  simp only [fixed, entry_recover hk hu ds hd]

def test (startMass : Nat) : Option Nat → Bool
  | none => false
  | some cutoff => decide (startMass ≤ cutoff)

/-- Use skip=0 for one direction and skip=K for the other. The initial
counter at the first cut is set to zero separately. -/
def readCounter (u t total startMass skip cap : Nat) (rs : List (List Row)) :=
  ((rs.drop skip).take cap).countP fun r =>
    test startMass (r[t]?.bind (recover u t total))

theorem readCounter_le (u t total startMass skip cap : Nat) (rs : List (List Row)) :
    readCounter u t total startMass skip cap rs ≤ cap :=
  Nat.le_trans List.countP_le_length (List.length_take_le ..)

theorem readCounter_rows (hu : 0 < u) {t : Nat} (ht : t ≤ h)
    (ds : List (Rank k u m h)) (startMass skip cap : Nat)
    (htotal : ∀ D ∈ (ds.drop skip).take cap, D.totals t = total) :
    readCounter u t total startMass skip cap (ds.map Rank.rows) =
      ((ds.drop skip).take cap).countP fun D =>
        test startMass (threshold k u total (D.hits t)) := by
  rw [readCounter, ← List.map_drop, ← List.map_take, List.countP_map]
  apply List.countP_congr
  intro D hD
  simp only [Function.comp_apply, Rank.rows, List.getElem?_map,
    List.getElem?_range (Nat.lt_succ_of_le ht), Option.map_some, Option.bind_some,
    ← htotal D hD, recover_row hu (D.hit_le t ht)]

end IntervalSums.CutCode
