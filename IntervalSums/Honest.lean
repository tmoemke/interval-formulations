/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Protocol
public import IntervalSums.Inherit
public import IntervalSums.Incoming

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical tags and their compatibility

The witness for a tag is chosen independently at each nonempty block.
The two packings on an edge need only agree at the marks handed down.
-/
namespace IntervalSums.Protocol
open Packets Geometry Prices Marks Finset
noncomputable section

variable {n H m : ℕ} {A S I D : Type} (P : Instance n A S I D)
    (L : Levels I H) (X : RankData n H) [Fintype D] (w : D → ℝ)

structure Honest (e a l : ℕ) (b : Tag n m) : Prop where
  turns : b.2.2 = Turns.memory _ a
  stores : Stores e (Turns.memory (2 * Full.cap m) a).val b.1 (allRecords P L X w m e a)
  header : ∀ k δ, live m e k δ →
    let M := X.block (e+δ) (a / 2^δ)
    grid P L w b e l k δ = readCell P (weight P L w (e+δ-k)) (resolution m k) M.lo M.hi

variable {P L X w} {e a l u k δ : ℕ} {T : Tree} {b : Tag n m}

theorem depth (hl : live m e k δ) : δ < 2*Full.cap m := by
  unfold live Full.cap at hl
  unfold Full.cap
  omega

theorem choose_tag (P : Instance n A S I D) (L : Levels I H) (w : D → ℝ) (m : ℕ)
    (hn : 0 < n) (hc : X.Canonical T e a l u) (hl : l < u) :
    ∃ b : Tag n m, Honest P L X w e a l b := by
  obtain ⟨c,hc'⟩ := pack_records P L X w m e a
  have ha := hc.occupied.mpr hl
  obtain ⟨gs,hg⟩ := pack_headers P L X w m hn ha
  refine ⟨(c,gs,Turns.memory _ a),rfl,hc',fun k δ hv => ?_⟩
  rw [grid,getHeader,dif_pos hv.1,dif_pos (depth hv),← (hc.endpoints ha).1]
  exact hg ⟨k,hv.1⟩ ⟨δ,depth hv⟩

theorem Honest.opens (hb : Honest P L X w e a l b) (hc : X.Canonical T e a l u)
    (hl : l < u) : opens P L w b e l u := by
  intro k hk he
  obtain ⟨hl',hu⟩ := hc.endpoints (hc.occupied.mpr hl)
  have he' : (X.block e a).hi = u-1 := by omega
  simpa only [Nat.add_zero,pow_zero,Nat.div_one,hl',he'] using
    hb.header k 0 ⟨hk,he,Nat.zero_le _⟩

theorem Honest.correct (hb : Honest P L X w e a l b) (hc : X.Canonical T e a l u)
    (hl : l < u) : correct P L w b T e l u := by
  intro k δ hv p i
  simp only [Demand.holds,task,hb.turns,hb.header k δ hv,
    suffix_pending _ _ _ _ _ _ _ (depth hv).le,offset,Turns.suffix (depth hv).le]
  have hs := hb.stores k hv.1 δ hv.2.2 p i
  rw [suffix_pending _ _ _ _ _ _ _ (depth hv).le] at hs
  rw [Route.restrict _ _ _ _ _ _ _ _ _ _ hs]
  exact incoming P L X w m hc hl k δ hv.2.1 hv.2.2 p i

theorem Honest.matches_child {bit r : ℕ} {t : Tag n m} (hbit : bit ≤ 1)
    (hb : Honest P L X w (e+1) a l b) (ht : Honest P L X w e (2*a+bit) r t)
    (hv : live m (e+1) k δ) (hd : δ+1 ≤ k+(m-k/2)) (p : Fin 96) (i : Fin 3) :
    ((task P L w b (e+1) l k δ p i).down e bit).Matches
      (task P L w t e r k (δ+1) p i) := by
  have he : e+(δ+1) = e+1+δ := by omega
  have hc : live m e k (δ+1) := ⟨hv.1,by rw [he]; exact hv.2.1,hd⟩
  have ha (j : ℕ) (q : ℕ) (s : ℕ) (h : s ≤ 2*Full.cap m) :
      offset j s (Turns.memory (2*Full.cap m) q).val = offset j s q := by
    simp only [offset,Turns.suffix h]
  have hstart : offset (e+1) δ b.2.2.val + bit*2^e = offset e (δ+1) t.2.2.val := by
    rw [hb.turns,ht.turns,ha _ _ _ (depth hv).le,ha _ _ _ (depth hc).le,inherit_offset _ _ _ _ hbit]
  have hkeys : ((task P L w b (e+1) l k δ p i).down e bit).keys =
      pendingAt m k e (δ+1) (2*a+bit) (pick k 0 p i) := by
    dsimp only [task,Demand.down]
    rw [hstart,hb.turns,ht.turns,ha _ _ _ (depth hc).le,
      suffix_pending _ _ _ _ _ _ _ (depth hv).le,inherit_pending _ _ _ _ _ _ _ hbit]
  refine ⟨?_,?_,?_,hstart,?_,?_⟩
  · simp only [Demand.down,task,he]
  · simp only [Demand.down,task,hb.header _ _ hv,ht.header _ _ hc,he,inherit_index _ _ _ hbit]
  · dsimp only [Demand.down,task]; omega
  · rw [hkeys]
    simp only [task,ht.turns,suffix_pending _ _ _ _ _ _ _ (depth hc).le]
  · intro ν hν
    rw [hkeys] at hν
    dsimp only [Demand.down,task]
    rw [hb.turns,ht.turns]
    exact (inherit_read P L X w m hbit hb.stores ht.stores hv.1 hd p i ν hν).symm

end
end IntervalSums.Protocol
