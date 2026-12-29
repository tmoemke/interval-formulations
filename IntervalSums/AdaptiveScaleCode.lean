/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScale
public import IntervalSums.MachineFoldPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Threshold lists for the two monotone profiles

Number positions from zero. Encode an antitone sequence by the number of
positions at or above each positive level. The increasing profile is read
in reverse. Empty and full prefixes have codes 0 and n, respectively.
The same representation can be built from sparse breakpoint lists.
-/
namespace IntervalSums.AdaptiveScale
open Machine

variable {n K W : ℕ}

def read (c : List ℕ) (j : ℕ) : ℕ :=
  (c.filter (fun r => decide (j < r))).length

def longest (c : List ℕ) := c.foldl max 0

def width (f : ℕ → ℕ) (c : List ℕ) (k : ℕ) :=
  longest (c.filter (fun r => decide (k < f (r-1))))

def encode (K : ℕ) (f : ℕ → ℕ) (c : List ℕ) : List ℕ :=
  (List.range K).map (width f c)

private theorem lt_fold_max (j a : ℕ) (c : List ℕ) :
    j < c.foldl max a ↔ j < a ∨ ∃ r ∈ c, j < r := by
  induction c generalizing a with
  | nil => simp
  | cons r c ih => simp [ih,or_assoc]

theorem lt_width (j k : ℕ) (f : ℕ → ℕ) (c : List ℕ) :
    j < width f c k ↔ ∃ r ∈ c, j < r ∧ k < f (r-1) := by
  simp only [width,longest,lt_fold_max,Nat.not_lt_zero,false_or,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun ⟨r,⟨hr,hk⟩,hj⟩ => ⟨r,hr,hj,hk⟩,fun ⟨r,hr,hj,hk⟩ => ⟨r,⟨hr,hk⟩,hj⟩⟩

private theorem range_count (K a : ℕ) :
    ((List.range K).filter (fun k => decide (k < a))).length = min K a := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : k < a
    · simp [h]; omega
    · simp [h]; omega

/-- It suffices to test the last position of each constant run.
The candidates need neither be sorted nor distinct. -/
structure Complete (n : ℕ) (f : ℕ → ℕ) (c : List ℕ) : Prop where
  bounded : ∀ r ∈ c, r ≤ n
  find : ∀ j < n, ∃ r ∈ c, j < r ∧ f (r-1) = f j

structure Represents (K : ℕ) (f : Fin n → ℕ) (c : List ℕ) : Prop where
  length : c.length = K
  bounded : ∀ r ∈ c, r ≤ n
  exact : ∀ j : Fin n, read c j.val = f j

theorem encode_correct {f : ℕ → ℕ} {c : List ℕ} {v : Fin n → ℕ}
    (hc : Complete n f c) (hfv : ∀ j : Fin n, f j.val = v j)
    (hm : Antitone v) (hb : ∀ j, v j ≤ K) :
    Represents K v (encode K f c) := by
  refine ⟨by simp [encode],?_,?_⟩
  · intro r hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
    by_contra! h
    obtain ⟨u,hu,hn,_⟩ := (lt_width _ _ _ _).mp h
    exact (hc.bounded _ hu).not_gt hn
  · intro j
    have H (k : ℕ) : j.val < width f c k ↔ k < v j := by
      rw [lt_width]
      constructor
      · rintro ⟨r,hr,hj,hk⟩
        have hle := hc.bounded r hr
        let z : Fin n := ⟨r-1,by omega⟩
        have hjz : j ≤ z := show j.val ≤ r-1 by omega
        have hz : f (r-1) = v z := hfv z
        rw [hz] at hk
        exact hk.trans_le (hm hjz)
      · intro hk
        obtain ⟨r,hr,hj,he⟩ := hc.find j.val j.isLt
        exact ⟨r,hr,hj,by rw [he,hfv]; exact hk⟩
    rw [read,encode,List.filter_map,List.length_map]
    simp only [Function.comp_def,H,range_count,min_eq_right (hb j)]

def extend (v : Fin n → ℕ) (j : ℕ) : ℕ := if h : j < n then v ⟨j,h⟩ else 0

def pack (K : ℕ) (v : Fin n → ℕ) := encode K (extend v) (List.range (n+1))

theorem pack_correct {v : Fin n → ℕ} (hm : Antitone v) (hb : ∀ j, v j ≤ K) :
    Represents K v (pack K v) := by
  refine encode_correct ⟨fun r hr => Nat.le_of_lt_succ (List.mem_range.mp hr),?_⟩
    (fun j => by simp [extend]) hm hb
  intro j hj
  exact ⟨j+1,List.mem_range.mpr (by omega),by omega,rfl⟩

def sequence (c : List ℕ) := table field c

theorem Represents.space {v : Fin n → ℕ} {c : List ℕ} (h : Represents K v c) :
    (sequence c).length ≤ K * (4*digits n + 3) := by
  have H := rows_bound (c.map field) (2*digits n + 1) (by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    have hd := digits_le (show 0 < digits n by unfold digits; omega)
      (lt_of_le_of_lt (h.bounded r hr) (show n < 2 ^ digits n from Nat.lt_log2_self))
    rw [length_field]
    omega)
  rw [List.length_map,h.length,show 2*(2*digits n+1)+1 = 4*digits n+3 by omega] at H
  exact H

structure Code where
  left : List ℕ
  right : List ℕ

def Code.tape (c : Code) := Frame.encode (sequence c.left) (sequence c.right)

def Code.represents (c : Code) (K : ℕ) (x : Profile n) : Prop :=
  Represents K x.left c.left ∧ Represents K (x.right ∘ Fin.rev) c.right

def Code.decode (c : Code) (n : ℕ) : Profile n :=
  ⟨fun j => read c.left j.val,fun j => read c.right j.rev.val⟩

theorem Code.correct {c : Code} {x : Profile n} (h : c.represents K x) :
    c.decode n = x ∧ c.tape.length ≤ 3*K*(4*digits n+3)+1 := by
  constructor
  · have hl := funext h.1.exact
    have hr := funext (fun j : Fin n => show read c.right j.rev.val = x.right j by
      simpa using h.2.exact j.rev)
    unfold decode
    rw [hl,hr]
  · have hl := h.1.space
    have hr := h.2.space
    rw [tape,Frame.length_encode,Nat.mul_assoc 3]
    omega

def compress (K : ℕ) (x : Profile n) : Code :=
  ⟨pack K x.left,pack K (x.right ∘ Fin.rev)⟩

variable {α : Type} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]
variable {L δ s B : α}

def Fits (δ s B : α) (x : Profile n) : Prop :=
  (∀ j, δ*s*x.left j ≤ B*s) ∧ (∀ j, δ*s*x.right j ≤ B*s)

theorem height_le (hd : 0 < δ) (hs : 0 < s) {a : ℕ} (ha : δ*s*a ≤ B*s) :
    a ≤ ⌊B/δ⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_right _ hs
  rwa [show a*δ*s = δ*s*(a:α) by ring]

theorem compress_represents {x : Profile n} (hx : x.ordered)
    (hd : 0 < δ) (hs : 0 < s) (hb : Fits δ s B x) :
    (compress ⌊B/δ⌋₊ x).represents ⌊B/δ⌋₊ x :=
  ⟨pack_correct hx.1 (fun j => height_le hd hs (hb.1 j)),
   pack_correct (fun _ _ hij => hx.2 (Fin.rev_le_rev.mpr hij))
     (fun j => height_le hd hs (hb.2 j.rev))⟩

/-- Exact decoder and concrete bit bound for the actual four-tape format. -/
theorem Branch.space {x : Profile n} {u : Fin n → α} (h : Branch L δ W s x u)
    (hl : 0 < L) (hd : 0 < δ) (hb : Fits δ s B x) :
    (compress ⌊B/δ⌋₊ x).decode n = x ∧
    (compress ⌊B/δ⌋₊ x).tape.length ≤ 3*⌊B/δ⌋₊*(4*(n.log2+1)+3)+1 :=
  Code.correct (compress_represents (h.ordered hl hd) hd h.positive hb)

end IntervalSums.AdaptiveScale
