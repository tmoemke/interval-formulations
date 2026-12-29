/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Pending
public import IntervalSums.Prices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous decoding at all active depths

The same family holds entries for several meetings on the path from the
root. At depth zero the full list is available to the pricing formula.
-/
namespace IntervalSums.Packets
open Geometry ListCode Finset
noncomputable section

abbrev Tables := ℕ → ℕ → Fin 96 → Fin 3 → ℕ → ℕ
abbrev Contents (m : ℕ) := Fin 96 → Fin 3 → Family m

def slice {m : ℕ} (f : Family m) (k : Fin (Full.cap m)) (δ : ℕ)
    (hd : δ ≤ k.val + (m-k.val/2)) : Row m k (δ-k.val) :=
  if h : δ < k.val then
    (show 0 = δ-k.val by omega) ▸ (f k).1 ⟨δ,h⟩
  else (f k).2 ⟨δ-k.val,by omega⟩

private def rearrange {m : ℕ} (f : ∀ k : Fin (Full.cap m), ∀ δ : ℕ,
    δ ≤ k.val + (m-k.val/2) → Row m k (δ-k.val)) : Family m :=
  fun k => (fun j => (show j.val-k.val = 0 by omega) ▸ f k j.val (by omega),
    fun i => (show k.val+i.val-k.val = i.val by omega) ▸ f k (k.val+i.val) (by omega))

private theorem rearrange_eq {m : ℕ} (f : ∀ k : Fin (Full.cap m), ∀ δ : ℕ,
    δ ≤ k.val + (m-k.val/2) → Row m k (δ-k.val))
    (k : Fin (Full.cap m)) (δ : ℕ) (hd : δ ≤ k.val + (m-k.val/2)) :
    slice (rearrange f) k δ hd = f k δ hd := by
  by_cases h : δ < k.val
  · simp [slice,h,rearrange]
    apply eq_of_heq
    exact (eqRec_heq ..).trans (eqRec_heq ..)
  · have hh : k.val+(δ-k.val) = δ := by omega
    simp [slice,h,rearrange]
    apply eq_of_heq
    refine HEq.trans (eqRec_heq ..) ?_
    congr
    exact proof_irrel_heq _ _

def read {m : ℕ} (e a : ℕ) (c : Contents m) : Tables := fun k δ p i =>
  if hk : k < Full.cap m then
    if hd : δ ≤ k + (m-k/2) then
      unpack (pendingAt m k e δ a (pick k 0 p i)) (slice (c p i) ⟨k,hk⟩ δ hd)
    else fun _ => 0
  else fun _ => 0

def Stores {m : ℕ} (e a : ℕ) (c : Contents m) (f : Tables) : Prop :=
  ∀ k < Full.cap m, ∀ δ ≤ k+(m-k/2), ∀ p i,
    ∀ ν ∈ pendingAt m k e δ a (pick k 0 p i), read e a c k δ p i ν = f k δ p i ν

structure Orderly (m : ℕ) (f : Tables) : Prop where
  mono : ∀ k δ p i, Monotone (f k δ p i)
  bound : ∀ k δ p i ν, f k δ p i ν < cells m k

theorem store (m e a : ℕ) (f : Tables) (ho : Orderly m f) :
    ∃ c : Contents m, Stores e a c f := by
  have he (p : Fin 96) (i : Fin 3) (k : Fin (Full.cap m)) (δ : ℕ)
      (_hd : δ ≤ k.val + (m-k.val/2)) : ∃ v : Row m k (δ-k.val),
      ∀ ν ∈ pendingAt m k e δ a (pick k 0 p i),
        unpack (pendingAt m k e δ a (pick k 0 p i)) v ν = f k δ p i ν :=
    pack (by unfold cells; positivity) (fits ..) _ (ho.mono k δ p i |>.monotoneOn _)
      fun ν _ => ho.bound _ _ _ _ ν
  choose v hv using he
  refine ⟨fun p i => rearrange (v p i), ?_⟩
  intro k hk δ hd p i ν hν
  unfold read
  rw [dif_pos hk,dif_pos hd,rearrange_eq]
  exact hv p i ⟨k,hk⟩ δ hd ν hν

theorem zero_depth {m e a : ℕ} {c : Contents m} {f : Tables} (h : Stores e a c f)
    (k : ℕ) (hk : k < Full.cap m) (p : Fin 96) (i : Fin 3) (ν : ℕ)
    (hν : ν ≤ Full.resolution m k) :
    read e a c k 0 p i ν = f k 0 p i ν :=
  h k hk 0 (Nat.zero_le _) p i ν (by simpa [pendingAt] using Nat.lt_succ_of_le hν)

end
end IntervalSums.Packets
