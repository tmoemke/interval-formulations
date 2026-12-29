/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Readout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical records at an incoming edge

A threshold still in flight lies inside this descendant's rank interval.
Searching for it over the whole meeting gives the same answer as searching
over the descendant alone, including jumps over the threshold and repeated
ranks. This identifies the canonical tables with the packet checks at every
nonempty subtree.
-/
namespace IntervalSums.Packets
open Geometry Prices Marks Finset
noncomputable section

variable {n H : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ) (m : ℕ)

theorem boundary_inside {e a l u z : ℕ} {T : Tree}
    (hc : X.Canonical T e a l u) (hl : l < u) (δ : ℕ)
    (hz : a*2^e ≤ z ∧ z ≤ a*2^e + 2^e) :
    let M := X.block (e+δ) (a / 2^δ)
    boundary M.rank M.lo z (M.hi+1) = boundary X.rankFn l z u := by
  intro M
  have ha := hc.occupied.mpr hl
  have hj := X.ancestor_mem ha δ
  obtain ⟨hl',hu'⟩ := hc.endpoints ha
  obtain ⟨hml,hmu⟩ := X.block_nested ha (k := δ) rfl
  obtain ⟨hb,hb'⟩ := boundary_bounds (r := X.rankFn) (z := z) hl.le
  apply boundary_eq (hml.trans (hl'.symm ▸ hb)) (hb'.trans (hu' ▸ Nat.succ_le_succ hmu))
  intro t _ ht
  let v : Fin (n+1) := ⟨t, ht.trans_le (Nat.succ_le_succ (X.block_hi ..))⟩
  let f : Fin (n+1) := ⟨l, hl.trans_le hc.upper⟩
  have hf : X.index e f = a := (hc.fibre f).mpr ⟨le_rfl,hl⟩
  have hr : M.rank t = X.r v := X.block_rank hj v
  rw [hr]
  by_cases ht₁ : t < l
  · have hh : X.index e v < a := lt_of_le_of_ne
      ((X.index_mono e (show v ≤ f from ht₁.le)).trans_eq hf)
      (fun he => ht₁.not_ge ((hc.fibre v).mp he).1)
    have hlt : X.r v < a * 2^e := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mp hh
    exact iff_of_true (hlt.trans_le hz.1) (ht₁.trans_le hb)
  by_cases ht₂ : u ≤ t
  · have hh : a < X.index e v := lt_of_le_of_ne
      (hf.symm.trans_le (X.index_mono e (show f ≤ v from le_of_not_gt ht₁)))
      (fun he => ht₂.not_gt ((hc.fibre v).mp he.symm).2)
    have hge : (a+1)*2^e ≤ X.r v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos e)).mp hh
    rw [Nat.succ_mul] at hge
    exact iff_of_false (not_lt.mpr (hz.2.trans hge)) (not_lt.mpr (hb'.trans ht₂))
  rw [← X.rankFn_at v]
  refine boundary_separates ?_ (le_of_not_gt ht₁) (lt_of_not_ge ht₂)
  intro x y _ hxy hy
  have hy' := hy.trans_le hc.upper
  rw [RankData.rankFn, RankData.rankFn, dif_pos (hxy.trans_lt hy'), dif_pos hy']
  exact X.mono (Fin.le_def.mpr hxy)

theorem incoming {e a l u : ℕ} {T : Tree}
    (hc : X.Canonical T e a l u) (hl : l < u)
    (k δ : ℕ) (hk : k ≤ e+δ) (hd : δ ≤ k+(m-k/2)) (p : Fin 96) (i : Fin 3) :
    let M := X.block (e+δ) (a / 2^δ)
    Route.packet (Route.threshold (e+δ-k) (m-k/2) (pick k 0 p i))
      (fun _ => readCell P (weight P L w (e+δ-k)) (resolution m k) M.lo M.hi)
      (allRecords P L X w m e a k δ p i) T (k+(m-k/2)-δ) e l u (offset e δ a)
      (pendingAt m k e δ a (pick k 0 p i)) := by
  by_cases hδ : δ = 0
  · subst δ
    have ha := hc.occupied.mpr hl
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ e from hk)
    simp only [offset, Nat.add_zero, pow_zero, Nat.mod_one, Nat.zero_mul, Nat.sub_zero,
      pendingAt, if_true, allRecords, Nat.div_one, Nat.add_sub_cancel]
    rw [← (hc.endpoints ha).1, ← (hc.endpoints ha).2]
    apply (scan_iff P X _ m (hc.block_valid ha) p i _).mpr
    simp only [record,Nat.add_sub_cancel,Full.resolution,implies_true]
  intro M
  let h := e+δ-k
  let d := m-k/2
  let b := pick k 0 p i
  let j := relIndex k (a / 2^δ) p i
  have ho : M.origin + offset e δ a = a*2^e := by
    unfold M offset
    rw [X.block_origin,pow_add]
    have he := congrArg (· * 2^e) (Nat.mod_add_div a (2^δ))
    simp only [Nat.add_mul] at he
    rw [← he]
    ring
  have he (ν) : (X.block h j).threshold (2^d) ν =
      M.origin + Route.threshold h d b ν := by
    unfold Block.threshold Route.threshold M
    rw [X.block_origin,X.block_width,X.block_origin,← (show h+k = e+δ from Nat.sub_add_cancel hk),
      pow_add]
    unfold j relIndex b
    ring
  rw [← Route.packet_shift _ _ _ _ _ _ _ _ _ _ M.origin,ho]
  have hz (ν) (_ : ν ∈ pendingAt m k e δ a b) :
      2^(e-(k+d-δ)) ∣ M.origin + Route.threshold h d b ν - a*2^e := by
    rw [← ho,Nat.add_sub_add_left,show e-(k+d-δ) = h-d by omega]
    have hb := (X.block h j).threshold_aligned (X.block_width h j) d ν
    rw [Block.threshold,Nat.add_sub_cancel_left,X.block_width] at hb
    exact Nat.dvd_sub (dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) _) hb)
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : h-d ≤ e)) _)
  rw [Route.valid _ _ _ _ _ _ _ _ _ _ hc.valid hz]
  intro ν hν
  simp only [pendingAt, if_neg hδ, Route.inside, mem_filter] at hν
  have hin : a*2^e ≤ M.origin + Route.threshold h d b ν ∧
      M.origin + Route.threshold h d b ν ≤ a*2^e + 2^e := by
    rw [← ho,add_assoc]
    exact ⟨Nat.add_le_add_left hν.2.1.le _, Nat.add_le_add_left hν.2.2.le _⟩
  simp only [allRecords, record, scan, Route.position, Full.resolution, Nat.sub_add_cancel hk]
  rw [he ν, boundary_inside X hc hl δ hin]
end
end IntervalSums.Packets
