/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalSlot
public import IntervalSums.SignedShifts
public import IntervalSums.SignedProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling from a fixed physical catalogue

A catalogue can be indexed by ordinary tuples in addition to the headers.
Each ordinary tuple can use several source families simultaneously.
The data in each context are fixed first. A local list test subsequently
chooses the comparison rules, the earlier observations, and a fitting
list of thresholds. A tuple count can sum over different address draws
and different such tests. Its positivity follows from the same table,
with no LP coordinates for the list of addresses or for the shifts.
-/
namespace IntervalSums.Upper.NamedKey
open Finset Classical Labels Labels.Multi Labels.Multi.Joint Flow Signed
noncomputable section

set_option synthInstance.maxSize 2048

variable {n m P r : ℕ} {Ω : Type} {F : AllocationFamily m} {H : PhysicalHeaders m}

structure LocalData (n P r : ℕ) (Ω : Type) (F : AllocationFamily m) (H : PhysicalHeaders m) where
  Q : Type
  key : Answer n m P r → Q
  ord : Q → Q → Prop
  read : Q → Answer n m P r → ℝ
  raw : Ω → Q → Answer n m P r
  source : Ω → ∀ i, Option (Row F H P i) → ℝ
  mass : Ω → ℝ
  addr : ∀ ω j, key (raw ω j) = j
  sorted : ∀ ω p q, ord p q → read p (raw ω p) ≤ read q (raw ω q)
  nonneg : ∀ ω, 0 ≤ mass ω
  pos : ∀ ω i c, 0 ≤ source ω i c

namespace LocalData

variable (A : LocalData n P r Ω F H)

def records := store A.key F H (entries F H A.raw A.source A.mass)

theorem records_nonneg (ω : Ω) (c : Compact F H n P r) : 0 ≤ A.records ω c :=
  store_nonneg _ _ _ _ (fun u p => mul_nonneg (A.nonneg u) (mul_nonneg
    ((Panel.truth_legal 8 (A.raw u) (A.sorted u)).nonneg p.1)
    (prod_nonneg fun i _ => A.pos u i _))) ω c

abbrev Request (i : Source m) := Fin (Comparison.Pivot.Band.perfect (m-i.1.val/2)).size

abbrev Query := ∀ i, Reading (fun ω => A.source ω i) (Request i)

def experimentOf (D : A.Query) := experiment F H A.ord A.read (fun i => (D i).R)

def values (D : A.Query) (ω : Ω) :=
  Sum.elim (fun j => A.read j (A.raw ω j)) (Sigma.uncurry (fun i => (D i).value ω))

structure Probe where
  D : A.Query
  I : Type
  finite : Fintype I
  q : I → ℕ
  T : Thresholds (A.experimentOf D).ord q
  fit : Fits T (A.experimentOf D).allows

variable {A}

def Probe.weight (u : A.Probe) (ω : Ω) :=
  A.mass ω * ∏ i, (u.D i).weight ω

def Probe.labels (u : A.Probe) (ω : Ω) : Label u.q :=
  u.T.labelOf (A.values u.D ω)

theorem Probe.observable [Fintype Ω] (u : A.Probe)
    (g : Label u.q → ℝ) (hg : ∀ y, 0 ≤ g y) :
    Observable A.records (fun ω => u.weight ω * g (u.labels ω)) := by
  letI := u.finite
  exact list_test A.key F H A.ord A.read A.raw A.source A.mass
    (fun i => (u.D i).V) (fun i => (u.D i).R)
    (fun ω i => (u.D i).weight ω) (fun ω i => (u.D i).value ω) A.addr
    (fun ω i => (u.D i).zero ω) A.sorted (fun ω i => (u.D i).feasible ω)
    A.nonneg (fun i => (u.D i).reads) (fun ω i => (u.D i).fixed ω) u.T u.fit g hg

end LocalData

/-- Ordinary tuple data are stored once. Each of the e families
has its own budget for occurrences at the same distance and depth. -/
structure Layout (n m P r e : ℕ) (Ω J : Type) where
  alloc : J → Fin e → Context n m P r → AllocationFamily m
  headers : J → Fin e → Context n m P r → PhysicalHeaders m
  localData : ∀ j b i, LocalData n P r Ω (alloc j b i) (headers j b i)

namespace Layout
variable {J : Type} {e : ℕ} (A : Layout n m P r e Ω J)

abbrev Column := Σ j, ∀ b, Catalogue (A.alloc j b) (A.headers j b)

instance [Finite J] : Finite A.Column := by
  unfold Column
  infer_instance

/-- Multiply within a single truthful word and shift, before signing. -/
def records (ω : Ω) (z : A.Column) :=
  ∏ b, (A.localData z.1 b (z.2 b).1).records ω (z.2 b).2

theorem records_nonneg (ω : Ω) (z : A.Column) : 0 ≤ A.records ω z :=
  prod_nonneg fun _ _ => LocalData.records_nonneg _ _ _

structure Batch where
  base : J
  header : Fin e → Context n m P r
  probe : ∀ b, (A.localData base b (header b)).Probe

variable {A}

abbrev Batch.Answers (u : A.Batch) := ∀ b, Label (u.probe b).q

def Batch.weight (u : A.Batch) (ω : Ω) := ∏ b, (u.probe b).weight ω

def Batch.answers (u : A.Batch) (ω : Ω) : u.Answers := fun b => (u.probe b).labels ω

theorem Batch.observable [Fintype Ω] (u : A.Batch)
    (f : u.Answers → ℝ) (hf : ∀ y, 0 ≤ f y) :
    Observable A.records (fun ω => u.weight ω * f (u.answers ω)) := by
  letI : ∀ b, Fintype (u.probe b).I := fun b => (u.probe b).finite
  intro p hp
  apply Observable.joint (L := fun b => Label (u.probe b).q)
    (fun b => (A.localData u.base b (u.header b)).records)
    (fun b => (u.probe b).weight) (fun b => (u.probe b).labels)
    (fun b => (u.probe b).observable) f hf p
  intro c
  exact hp ⟨u.base,fun b => ⟨u.header b,c b⟩⟩

variable (A)

structure Terms where
  Y : Type
  finite : Fintype Y
  batch : Y → A.Batch
  pay : ∀ y, (batch y).Answers → ℝ
  pos : ∀ y z, 0 ≤ pay y z

attribute [instance] Terms.finite

variable {A}

def Terms.value (u : A.Terms) (ω : Ω) :=
  ∑ y, (u.batch y).weight ω * u.pay y ((u.batch y).answers ω)

theorem Terms.observable [Fintype Ω] (u : A.Terms) :
    Observable A.records u.value :=
  Observable.sum _ fun y => (u.batch y).observable (u.pay y) (u.pos y)

variable {S T : Type} [DecidableEq T] {G : System S T}
    {X : Type} [Fintype Ω] [Fintype X] (B : Layout n m P r e (Ω × X) J)
    (w : Ω → X → ℝ) (hw : ∀ ω x, 0 ≤ w ω x)
    (L : Ω × X → Law (Flow.Tree T))

theorem sample (ht : ∀ ω, ∑ x, w ω x = 1)
    (hn : ∀ z, (L z).Normal) (hs : ∀ z, (L z).Supports G.Accepted)
    (terms : T → B.Terms)
    (hc : ∀ t z, (L z).avg (fun x => x.count t) = (terms t).value z) :
    Sample (averaged w B.records)
      (fun ω => Law.mix (w ω) (hw ω) (fun x => L (ω,x))) G := by
  refine average_sample _ _ hw ht ⟨hn,hs,?_⟩
  intro t
  simp_rw [hc]
  exact (terms t).observable

variable [Fintype S] [DecidableEq S] [Fintype T]

include hw in
theorem draw (ht : ∀ ω, ∑ x, w ω x = 1)
    (hn : ∀ z, (L z).Normal) (hs : ∀ z, (L z).Supports G.Accepted)
    (terms : T → B.Terms)
    (hc : ∀ t z, (L z).avg (fun x => x.count t) = (terms t).value z)
    (hr : G.RootsSeparate) (p : Ω → ℝ) (hu : ∑ ω, p ω = 1)
    (hp : Positive p (averaged w B.records)) :
    ∃ K : Law (Flow.Tree T), K.Normal ∧ K.Supports G.Accepted ∧
      ∀ f, K.avg (Flow.Tree.total f) =
        eval p (average w (fun z => (L z).avg (Flow.Tree.total f))) := by
  have hh := B.sample w hw L ht hn hs terms hc
  obtain ⟨K,h₁,h₂,h₃⟩ := hh.draw hr hu hp
  refine ⟨K,h₁,h₂,fun f => ?_⟩
  rw [h₃]
  simp only [Law.mix_avg]
  rfl

end Layout

end
end IntervalSums.Upper.NamedKey
