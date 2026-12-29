/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RawKey

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Explicit leaf names for the eight raw slots

Store a padded path and its length, the first index and the length
minus one of the block, and the refinement flag. This permits reading
a raw value even when there are no probes on the corresponding section.
The physical header supplies the root, and the distance and global
parameters determine the original tree size and refinement budget.
-/
namespace IntervalSums.Upper.NamedKey
open Classical Finset Mixed Lower Comparison.Pivot.Band Anchor.Subdivision
noncomputable section

abbrev Code (n m : ℕ) := Fin (Packets.digits n + 1) × (Fin (Packets.digits n) → Bool) ×
  Fin (2^m) × Fin (2^m) × Bool

variable {n m M d f : ℕ}

def encode (hm : M < 2^m) (hf : f < Packets.digits n) (u : LeafName M d f) :
    Code n m :=
  ⟨⟨u.path.length,by have := u.depth; omega⟩,
    fun j => if h : j.val < u.path.length then u.path[j.val] else false,
    ⟨u.first,by have := u.bound; have := u.pos; omega⟩,
    ⟨u.n-1,by have := u.bound; omega⟩,u.fine⟩

def path (b : Code n m) : List Bool :=
  List.ofFn fun j : Fin b.1.val => b.2.1 (j.castLE (Nat.le_of_lt_succ b.1.isLt))

theorem path_encode (hm : M < 2^m) (hf : f < Packets.digits n) (u : LeafName M d f) :
    path (encode hm hf u) = u.path := by
  apply List.ext_getElem
  · simp [path,encode]
  intro i _ _
  simp [path,encode]

/-- Reject malformed names when a header fixes the leaf parameters. -/
def decode (M d f : ℕ) (b : Code n m) : Option (LeafName M d f) :=
  let j := b.2.2.1.val
  let s := b.2.2.2.1.val + 1
  let fine := b.2.2.2.2
  if h : (path b).length ≤ f+1 ∧ j+s ≤ M+1 ∧ (fine = true → s ≤ d^4) ∧
      (fine = false → s = 1) then
    some ⟨path b,j,s,fine,h.1,Nat.succ_pos _,h.2.1,h.2.2.1,h.2.2.2⟩
  else none

theorem decode_encode (hm : M < 2^m) (hf : f < Packets.digits n) (u : LeafName M d f) :
    decode M d f (encode hm hf u) = some u := by
  have he : u.n-1+1 = u.n := Nat.sub_add_cancel u.pos
  unfold decode
  dsimp only
  split
  · exact congrArg some (LeafName.ext (path_encode hm hf u) rfl rfl he)
  · rename_i h
    apply False.elim
    apply h
    rw [path_encode]
    simp only [encode,he]
    exact ⟨u.depth,u.bound,u.small,u.single⟩

theorem encode_injective (hm : M < 2^m) (hf : f < Packets.digits n) :
    Function.Injective (encode (d := d) hm hf) := by
  intro u v h
  have he := congrArg (decode M d f) h
  rwa [decode_encode,decode_encode,Option.some_inj] at he

theorem tree_bound (m k : ℕ) : (perfect (m - k/2)).size < 2^m := by
  rw [perfect_size]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le m (k/2)))
  exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)

theorem header_bound {P : ℕ} (b : ShortHeader.Code n m P) (v : ℝ) :
    ((ShortHeader.decode b v).physical P).f < Packets.digits n :=
  b.2.1.2.isLt

/-- Recover the final position from the root, code and local number alone. -/
def read (M d f : ℕ) (c : Anchor.Cell) (b : Code n m)
    (y : Comparison.Number (Anchor.localBits d)) : Option ℝ :=
  (decode M d f b).map fun u => (LeafName.cells M d f (Anchor.localBits d) c).V u y

theorem read_encode (hm : M < 2^m) (hf : f < Packets.digits n) (c : Anchor.Cell)
    (u : LeafName M d f) (y : Comparison.Number (Anchor.localBits d)) :
    read M d f c (encode hm hf u) y =
      some ((LeafName.cells M d f (Anchor.localBits d) c).V u y) := by
  rw [read,decode_encode]
  rfl

/-- For a truthful subdivision this gives its actual final cell endpoint,
with no assumption that the pivot is visible in a probe row. -/
theorem read_witness {k P : ℕ} {c : Anchor.Cell} {g : ℝ} {z : ℕ → ℝ}
    (W : Witness z (D P k) (m-k/2) (Anchor.localBits (D P k)) f
      (perfect (m-k/2)).size g c) (hz : Monotone z) (hf : f < Packets.digits n)
    (i : Fin (perfect (m-k/2)).size) :
    read (perfect (m-k/2)).size (D P k) f c
      (encode (tree_bound m k) hf (W.leaf hz i)) (W.value hz i) =
      some (merge z c W.b W.e ((perfect (m-k/2)).orderAt 0 i)).lo := by
  rw [read_encode]
  exact congrArg some (W.read_value hz i)

/-- At a given occurrence the raw entry supplies the number and the
header supplies the root. No lookup in the probe record is involved. -/
def readKey {P r : ℕ} (H : PhysicalHeaders m) (x : RawEntry n m P r) (b : Code n m) :
    Option ℝ :=
  let h := RawRole.header H x.2.2.1
  read (perfect (m-x.1.val/2)).size (D P x.1) h.f h.c b x.2.2.2.2.2

theorem readKey_witness {P r : ℕ} {g : ℝ} {z : ℕ → ℝ} (H : PhysicalHeaders m)
    (k : Fin (Full.cap m)) (group : Fin r) (role : RawRole m k) (v : Fin (n+2))
    (W : Witness z (D P k) (m-k.val/2) (Anchor.localBits (D P k))
      (RawRole.header H role).f (perfect (m-k.val/2)).size g (RawRole.header H role).c)
    (hz : Monotone z) (hf : (RawRole.header H role).f < Packets.digits n)
    (i : Fin (perfect (m-k.val/2)).size) :
    readKey H (RawKey.ofPivot k group role v i (W.value hz i))
      (encode (tree_bound m k) hf (W.leaf hz i)) =
      some (merge z (RawRole.header H role).c W.b W.e ((perfect (m-k.val/2)).orderAt 0 i)).lo :=
  read_witness W hz hf i

abbrev Eight (n m : ℕ) := Fin 8 → Code n m

theorem count (n m : ℕ) :
    Fintype.card (Code n m) ≤ 2^(2*Packets.digits n + 2*m + 1) := by
  simp only [Code,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
  rw [two_mul,two_mul,add_assoc,add_assoc,add_assoc,pow_add,pow_add,pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

theorem eight_count (n m : ℕ) :
    Fintype.card (Eight n m) ≤ 2^((2*Packets.digits n + 2*m + 1)*8) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (count n m) _

theorem digits_bound {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) :
    (Packets.digits n : ℝ) ≤ logTwo N + 5 := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have he : (5:ℝ)*n+1 ≤ 2^(3:ℕ)*N := by
    exact_mod_cast (show 5*n+1 ≤ 2^3*N by omega)
  have hl := log_mono (by positivity) he
  rw [log_mul (by positivity) hn',log_dyadic] at hl
  have hc := clog_le (n := 5*n+1) (by omega)
  unfold Packets.digits
  push_cast at *
  linarith

theorem allowance {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P b : ℕ) :
    (Nat.card (Eight n m) : ℝ) ≤ (2:ℝ)^((104:ℝ) * (logTwo N + overhead P m b)) := by
  rw [Nat.card_eq_fintype_card]
  apply (Nat.cast_le (α := ℝ) |>.mpr (eight_count n m)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hh : 1 ≤ logTwo (P + Full.cap m + 10 : ℝ) :=
    log_two.symm.le.trans (log_mono (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) P,Nat.cast_nonneg (α := ℝ) (Full.cap m)]))
  have hr : (P + Full.cap m + 10 : ℝ) ≤ raw P m := le_mul_of_one_le_right (by positivity) hh
  have hs : 0 ≤ seeds P m := sum_nonneg fun _ _ => sq_nonneg _
  have hh' : 0 ≤ headers P m := by unfold headers; positivity
  have he : 0 ≤ extras m b := by unfold extras; positivity
  push_cast
  unfold overhead
  linarith [digits_bound hn hN,cap_cast m,Nat.cast_nonneg (α := ℝ) m,
    Nat.cast_nonneg (α := ℝ) P,input_log hn hN]

abbrev Family (n m P r : ℕ) :=
  (ShortHeader.Family n m P r × RawKey.Eight n m P r) × Eight n m

theorem combined {N : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (m P r b : ℕ) :
    (Nat.card (Family n m P r) : ℝ) ≤
      (2:ℝ)^(((208*r+(r+13)*8+104 : ℕ) : ℝ) * (logTwo N + overhead P m b)) := by
  rw [Nat.card_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,add_mul,
    Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (RawKey.combined hn hN m P r b) (allowance hn hN m P b)
    (by positivity) (by positivity)

abbrev Index (n m P r : ℕ) := Family n m P r × PhysicalSeeds m P

set_option synthInstance.maxSize 256 in
instance familyFinite (n m P r : ℕ) : Finite (Family n m P r) := by
  unfold Family
  infer_instance

/-- Every slot gets a full leaf code, including unused slots. The bound
allows allocations and headers to vary with all the stored data. -/
theorem size (a r e : ℕ) :
    ∃ C : ℕ, ∀ (p : Exponent) (n N : ℕ) (Q : ℝ), 2 ≤ n → n ≤ N → 1 ≤ Q →
      beta p n Q ≤ Real.sqrt Q →
      ∀ (F : Index n (height a Q) (moment p n Q) r → AllocationFamily (height a Q))
        (H : Index n (height a Q) (moment p n Q) r → PhysicalHeaders (height a Q)),
      (Nat.card (PhysicalCatalogue (moment p n Q) F H) : ℝ)^e ≤
        (2:ℝ)^(C * (Q * logTwo (2 + beta p n Q))) * (N:ℝ)^C := by
  obtain ⟨C,hC⟩ := physical_size a 0 (208*r+(r+13)*8+104) e
  exact ⟨C,fun p n N Q hn hN hQ h =>
    hC p n N Q hn hN hQ h _ (combined hn hN _ _ r 0)⟩

end
end IntervalSums.Upper.NamedKey
