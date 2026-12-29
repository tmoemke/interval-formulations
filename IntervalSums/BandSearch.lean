/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotDeletion
public import IntervalSums.PivotOrder

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# One search order for partially described groups

Use the first mark of a cell as the offset of its first bin. A cell of
n marks has at most n bins. Outside that interval a pivot can answer a
comparison from its own descriptor alone. Inside it, use the cell's
boundary in local coordinates. The global search tree and its indices
stay fixed as descriptors are exposed and deleted.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
noncomputable section

structure Rule (d : ℕ) where
  start : ℕ
  last : ℕ
  cut : ℕ → Number d
  read : ℕ → ℝ
  mono : Monotone read

variable {m d U a b s R : ℕ} {hU : 0 < U} {x : Requests}
    (p : Fin x.size → Rule d) (t : Seed U hU)

def Rule.stop (u : Rule d) := u.start + u.last

def Rule.threshold (u : Rule d) (j : ℕ) := u.cut (j+1-u.start)

def Rule.answer (u : Rule d) (j : ℕ) (v : Bool) :=
  if j < u.start then false else if u.stop ≤ j then true else v

def Rule.decode (u : Rule d) (j : ℕ) := u.read (j-u.start)

def feed (x : Requests) (p : Fin x.size → Rule d) (t : Seed U hU)
    (z : Replies x.size R U) : Answers x.size R :=
  fun i j => (p i.1).answer j (less t ((p i.1).threshold j)
    (scriptOracle (fun k => z (i,k))))

theorem feed_eq {p' : Fin x.size → Rule d} {z w : Replies x.size R U}
    (i : Budget.Name x.size R) (hp : p i.1 = p' i.1)
    (he : ∀ k, z (i,k) = w (i,k)) :
    feed x p t z i = feed x p' t w i := by
  funext k
  simp only [feed,hp,he]

variable (F : Scale x m a b s)

def search (K : Finset (Fin x.size)) (hK : K.card ≤ s) :
    Budget.Cut x.size (s*(b+2)^2) (prime U hU) (steps U) d where
  before := x.before
  rank := x.rank
  decrease := x.before_lt
  tapes _ := t
  choose z i := (p i.1).threshold (x.midpoint 0 m (feed x p t z) i)
  earlier := by
    intro i z w he
    rw [x.midpoint_past 0 m _ (feed x p t w) i
      (fun j hj => feed_eq (x := x) p t (p' := p) j rfl (he j hj))]
  lengths z := x.selected 0 m K (feed x p t z)
  budget z := x.selected_bound K _ F.height (Nat.zero_le m)
    (by simpa using F.span) hK F.pos F.enough
  past := by
    intro i z w he
    exact x.selected_past _ _ _ _ _ i.1 (fun j hj r =>
      feed_eq (x := x) p t (p' := p) (j,r) rfl (he (j,r) (Or.inl hj)))

theorem thin (K : Finset (Fin x.size)) (hK : K.card ≤ s) :
    (search p t F K hK).Thin (picks s b) := by
  intro z
  apply le_trans _ (x.kept_bound K F.height hK F.pos F.enough)
  apply card_le_card
  intro i hi
  by_contra hn
  simpa [search,selected,hn] using (mem_filter.mp hi).2

theorem closed (K L : Finset (Fin x.size)) (hK : K.card ≤ s) :
    (search p t F K hK).Kept (x.kept L ×ˢ univ) := by
  intro i hi j hj
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have he := (mem_product.mp hi).1
  rcases hj with hj|⟨hj,_⟩
  · exact x.kept_closed L _ he _ hj
  rwa [hj]

def proxy (x : Requests) (p : Fin x.size → Rule d) (t : Seed U hU)
    (m : ℕ) (z : Replies x.size R U) (i : Fin x.size) :=
  (p i).decode (x.guess m (feed x p t z) i)

end
end IntervalSums.Comparison.Pivot.Band
