/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedCopy

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# List laws at starts and at discarded slots

At a start use a key that fixes the relevant proxy labels. The
distribution on the labeled list is then the same product at every
truthful occurrence. At a discard, different words may give different
list laws. Only invariance under permutation has to survive.
-/
namespace IntervalSums.Signed
open Classical Finset Flow Flow.System
noncomputable section

variable {Ω T S D A I B : Type} [Fintype Ω] [Fintype T] [DecidableEq T] [DecidableEq D]
    (p : Ω → ℝ) (L : Ω → Law (Flow.Tree T)) (key : T → D) (b : D)
    {G : System S T} [Fintype S] [DecidableEq S] {ρ : S → ℝ}
    (h : G.Feasible ρ (signedTuples p L))

def continued := (fiber h key b).bind (fun t => G.graft t h.kernel)

theorem top (f : T → ℝ) : (continued p L key b h).avg (fun x => f x.top) =
    (fiber h key b).avg f := by
  rw [continued,Law.bind_avg]
  refine Law.avg_congr _ fun t ht => ?_
  change 0 < if key t = b then signedTuples p L t / push key (signedTuples p L) b else 0 at ht
  split at ht
  · have hp : 0 < signedTuples p L t :=
      (h.nonneg t).lt_of_ne (fun he => by rw [← he,zero_div] at ht; exact lt_irrefl _ ht)
    have hn : (G.graft t h.kernel).Normal :=
      graft_normal fun s hs => (h.kernel_spec s (h.child_pos hp hs)).1
    exact ((G.graft t h.kernel).avg_congr (g := fun _ => f t)
      (fun i hi => congrArg f (G.graft_top h.kernel t i hi))).trans
      ((G.graft t h.kernel).avg_const hn _)
  exact (lt_irrefl _ ht).elim

theorem start [Fintype I] [DecidableEq I] (w : Law A) (z : T → I → A)
    (hp : 0 < push key (signedTuples p L) b)
    (hz : FixedLaw L key b z (w.iid I)) (f : (I → A) → ℝ) :
    (continued p L key b h).avg (fun x => f (z x.top)) = (w.iid I).avg f :=
  (top p L key b h (fun t => f (z t))).trans (conditional p L key b h hp hz f)

theorem discard (z : T → I → A)
    (hs : ∀ ω (τ : Equiv.Perm I) (f : (I → A) → ℝ),
      localTotal L key b (fun t => f (z t ∘ τ)) ω = localTotal L key b (fun t => f (z t)) ω) :
    Flow.Sample.Exchangeable (continued p L key b h) (fun x => z x.top) := by
  intro τ f
  change (continued p L key b h).avg (fun x => f (z x.top ∘ τ)) =
    (continued p L key b h).avg (fun x => f (z x.top))
  rw [top p L key b h (fun t => f (z t ∘ τ)),top p L key b h (fun t => f (z t))]
  rw [fiber_avg,fiber_avg,local_eval,local_eval]
  exact congrArg (fun u => eval p u / push key (signedTuples p L) b)
    (funext fun ω => hs ω τ f)

variable [Fintype I] [DecidableEq I] [Fintype B] {X : Type}
    (v : Ω → B → Law X) (K : Ω → B → (I → X) → Law (I → A))
    (mass : Ω → B → ℝ) (z : T → I → A)
    (occ : ∀ ω f, localTotal L key b (fun t => f (z t)) ω =
      ∑ j, mass ω j * (((v ω j).iid I).bind (K ω j)).avg f)

include occ in
theorem discard_lists (hp : ∀ ω j, Flow.Sample.Permutes (K ω j)) :
    Flow.Sample.Exchangeable (continued p L key b h) (fun x => z x.top) := by
  apply discard
  intro ω τ f
  rw [occ ω (fun y => f (y ∘ τ)),occ ω f]
  exact sum_congr rfl fun j _ => congrArg (mass ω j * ·)
    (Flow.Sample.labeled_exchangeable (v ω j) (K ω j) (hp ω j) τ f)

omit [Fintype Ω] [Fintype T] [DecidableEq T] in
include occ in
theorem fixed_start (w : Law A) (hw : w.Normal) (r : Ω → B → X → A)
    (he : ∀ ω j f, (((v ω j).map (r ω j)).iid I).avg f = (w.iid I).avg f)
    (hk : ∀ ω j x, (K ω j x).Supports fun y => y = r ω j ∘ x)
    (hn : ∀ ω j x, (K ω j x).Normal) :
    FixedLaw L key b z (w.iid I) := by
  intro ω f
  rw [occ ω f,occ ω (fun _ => 1),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hi (g) := Flow.Sample.labeled_start (v ω j) (K ω j) (r ω j)
    (hk ω j) (hn ω j) g
  have ht : (w.iid I).avg (fun _ => 1) = 1 := Law.iid_normal _ hw
  rw [hi,hi,he,he,ht,mul_one]

end
end IntervalSums.Signed
