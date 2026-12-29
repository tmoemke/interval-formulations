/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformBinSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An objective-independent record of the endpoint search

Each walk is indexed by a requested set of probes with their answers.
Replay of a realized record gives the same bin search and the same
estimate. No threshold or objective coefficient occurs in the test
for accepting a record.
-/

namespace IntervalSums.Upper.Uniform
open Finset Classical Comparison
noncomputable section

abbrev Request (U : ℕ) := ↥(requests (Nat.clog 2 U) (steps U))
abbrev Record (U k : ℕ) := Fin k → Request U

namespace Request

variable {U d : ℕ} {hU : 0 < U}

def holds (e : Request U) (r : Oracle (steps U)) :=
  ∀ i p a, e.val i = some (p,a) → r p = a

def empty (U : ℕ) : Request U :=
  ⟨fun _ => none, by
    exact encodes (Nat.clog 2 U) (path (fun _ => (false,false,false))) (fun _ => none)⟩

theorem empty_holds (U : ℕ) (r : Oracle (steps U)) : holds (empty U) r :=
  fun _ _ _ h => by contradiction

def observe (s : Seed U hU) (a : Number d) (r : Oracle (steps U)) : Request U :=
  let f := plan s a r
  let q := addresses (Nat.clog 2 U) f
  ⟨fun i => some (q i,r (q i)),encodes _ f (fun i => some (r (q i)))⟩

theorem observed (s : Seed U hU) (a : Number d) (r : Oracle (steps U)) :
    holds (observe s a r) r := by
  intro i p b h
  exact (congrArg (fun x => r x.1 = x.2) (Option.some.inj h)).mp rfl

theorem same {s : Seed U hU} {a : Number d} {r r' : Oracle (steps U)}
    (hr : holds (observe s a r) r') :
    observe s a r' = observe s a r ∧ less s a r' = less s a r := by
  have he (i) :
      r' (addresses (Nat.clog 2 U) (plan s a r) i) = r (addresses (Nat.clog 2 U) (plan s a r) i) :=
    hr i _ _ rfl
  obtain ⟨hl,ha⟩ := only_reads (Nat.clog 2 U) s a r r' he
  refine ⟨Subtype.ext (funext fun i => ?_),hl⟩
  simp only [observe,ha,he]

end Request

namespace Record
variable {U d : ℕ} {hU : 0 < U}

def holds {k : ℕ} (e : Record U k) (r : Oracle (steps U)) :=
  ∀ i, Request.holds (e i) r

def log (s : Seed U hU) (a : ℕ → Number d) (r : Oracle (steps U)) :
    (k : ℕ) → ℕ → ℕ → Record U k
  | 0, _, _ => Fin.elim0
  | k+1, l, u =>
      if l < u then
        let j := (l+u)/2
        Fin.cons (Request.observe s (a j) r)
          (if less s (a j) r then log s a r k l j else log s a r k (j+1) u)
      else fun _ => Request.empty U

theorem valid (s : Seed U hU) (a : ℕ → Number d) (r : Oracle (steps U)) (k l u : ℕ) :
    holds (log s a r k l u) r := by
  induction k generalizing l u with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [log]
    split
    · intro i
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact Request.observed _ _ _
      | succ i =>
        simp only [Fin.cons_succ]
        split <;> exact ih _ _ i
    exact fun _ => Request.empty_holds _ _

theorem replay (s : Seed U hU) (a : ℕ → Number d) (r r' : Oracle (steps U)) (k l u : ℕ)
    (hr : holds (log s a r k l u) r') :
    log s a r' k l u = log s a r k l u ∧
    Anchor.Search.findBin (fun j => less s (a j) r') k l u =
      Anchor.Search.findBin (fun j => less s (a j) r) k l u := by
  induction k generalizing l u with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [log] at hr
    rw [log,log,Anchor.Search.findBin,Anchor.Search.findBin]
    by_cases h : l < u
    · simp only [if_pos h] at hr ⊢
      have hh := hr 0
      simp only [Fin.cons_zero] at hh
      obtain ⟨ho,he⟩ := Request.same hh
      rw [ho,he]
      split
      · rename_i ht
        obtain ⟨hr',hb⟩ := ih l ((l+u)/2) (fun i => by
          simpa only [Fin.cons_succ,if_pos ht] using hr i.succ)
        exact ⟨congrArg _ hr',hb⟩
      · rename_i ht
        obtain ⟨hr',hb⟩ := ih ((l+u)/2+1) u (fun i => by
          simpa only [Fin.cons_succ,if_neg ht] using hr i.succ)
        exact ⟨congrArg _ hr',hb⟩
    simp only [if_neg h,and_self]

end Record
end
end IntervalSums.Upper.Uniform
