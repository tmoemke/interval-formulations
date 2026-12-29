/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedFlow
public import IntervalSums.SignedLabels

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling from observable tuple counts

The truthful tree above each word may use its own random choices.
An enlarged tuple can be tested by a nonnegative function of a joint
list, followed by averaging over address choices. Only the original
records have to be nonnegative in the LP. This argument retains all
correlations among the lists visible at one tuple.
-/
namespace IntervalSums.Signed
open Finset Classical Flow Flow.System Labels Labels.Multi Labels.Multi.Joint
noncomputable section

variable {Ω C D P I : Type} [Fintype Ω] (M : Ω → C → ℝ)

/-- The test is nonnegative on every signed combination whose record
coordinates are nonnegative. It need not be an individual record. -/
def Observable (f : Ω → ℝ) : Prop := ∀ p : Ω → ℝ, Positive p M → 0 ≤ eval p f

namespace Observable

theorem entry (c : C) : Observable M (fun ω => M ω c) := fun _ h => h c

theorem zero : Observable M (fun _ => 0) := by
  intro p _
  simp [eval]

variable {M} {f g : Ω → ℝ}

theorem add (h : Observable M f) (k : Observable M g) :
    Observable M (fun ω => f ω + g ω) := by
  intro p hp
  simpa only [eval,mul_add,sum_add_distrib] using add_nonneg (h p hp) (k p hp)

theorem scale (h : Observable M f) {a : ℝ} (ha : 0 ≤ a) :
    Observable M (fun ω => a * f ω) := by
  intro p hp
  simpa only [eval,mul_sum,mul_left_comm a] using mul_nonneg ha (h p hp)

theorem sum [Fintype I] (v : I → Ω → ℝ) (hv : ∀ i, Observable M (v i)) :
    Observable M (fun ω => ∑ i, v i ω) := by
  intro p hp
  simp only [eval,mul_sum]
  rw [sum_comm]
  exact sum_nonneg fun i _ => hv i p hp

theorem average (A : Law I) (v : I → Ω → ℝ) (hv : ∀ i, Observable M (v i)) :
    Observable M (fun ω => A.avg fun i => v i ω) :=
  sum (fun i ω => A.weight i * v (A.draw i) ω)
    (fun i => (hv _).scale (A.nonneg i))

theorem labels [Fintype I] {q : I → ℕ} {V : Space D} {R : Experiment P D}
    (N : Ω → D → ℝ) (hn : ∀ c, Observable M (fun ω => N ω c))
    (h : ∀ ω, Feasible V (N ω)) (r : Reads V R) (T : Thresholds R.ord q)
    (fit : Fits T R.allows) (L : Ω → Law (Label q)) (hl : ∀ ω, R.Realizes (N ω) T (L ω))
    (k : Label q → ℝ) (hk : ∀ y, 0 ≤ k y) :
    Observable M (fun ω => (L ω).avg k) :=
  fun p hp => test_nonneg p N T L (fun c => hn c p hp) h r fit hl k hk

end Observable

variable {S T U V : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {H : System S T} {G : System U V}
    (L : Ω → Law (Flow.Tree T))

structure Sample (H : System S T) : Prop where
  normal : ∀ ω, (L ω).Normal
  support : ∀ ω, (L ω).Supports H.Accepted
  counts : ∀ t, Observable M (fun ω => (L ω).avg (fun x => x.count t))

namespace Sample
variable {M L} (h : Sample M L H) {p : Ω → ℝ}

omit [Fintype S] [DecidableEq S] [Fintype T] in
include h in
theorem nonneg (hp : Positive p M) (t : T) : 0 ≤ signedTuples p L t :=
  h.counts t p hp

include h in
theorem draw (hr : H.RootsSeparate) (ht : ∑ ω, p ω = 1) (hp : Positive p M) :
    ∃ K : Law (Flow.Tree T), K.Normal ∧ K.Supports H.Accepted ∧
      ∀ f, K.avg (Flow.Tree.total f) = eval p (fun ω => (L ω).avg (Flow.Tree.total f)) := by
  obtain ⟨K,hn,hs,hk,_⟩ :=
    signed_sample p L hr ht h.normal h.support (h.nonneg hp)
  exact ⟨K,hn,hs,hk⟩

include h in
theorem joint [Fintype V] [DecidableEq V] (q : Projection H G) (hr : G.RootsSeparate)
    (ht : ∑ ω, p ω = 1) (hp : Positive p M) :
    ∃ d : JointSampling q (push q.tuple (signedTuples p L)),
      d.initial = H.signedRoots p L ∧ d.weight = signedTuples p L ∧
      ∀ v f, (d.draw v).avg f = eval p (fun ω => (L ω).avg
        (Flow.Tree.total (fun t => if q.tuple t = v then f t else 0))) :=
  signed_joint p L q hr ht h.normal h.support (h.nonneg hp)

end Sample
end
end IntervalSums.Signed
