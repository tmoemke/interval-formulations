/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicSlots
public import IntervalSums.MachineWordsSigned

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An original graph input without a slot map

We compute the map from the availability flags and increments on tape.
Availability includes the endpoint checks. Consequently the last layer
can use fewer slots than the maximum over its allowed arcs would charge.
Only the auxiliary map changes. The path set, exact prefixes, labels
and score functions stay the same.
-/

namespace IntervalSums.Machine.Words.Signed
open Finset CutParameters CutGraph CutLocal Dyadic

section
variable {V G Y C I D A : Type} {n : ℕ} (p : Signed V G Y C I D A n)

/-- Original graph, coordinate and query names, accuracy, signed weights,
query tables, arc prices and score descriptions. -/
def rawInput :=
  Frame.encode p.graph (Frame.encode (table p.key p.qs.data)
    (Frame.encode (Frame.encode (ratField p.ε)
      (Frame.encode (table (address p.key p.Z.query p.Z.cut p.Z.w) p.ds.data)
        (coords (raw p.key p.Z.a p.Z.b p.Z.scale) p.cs.data p.qs.data)))
      (Frame.encode (Reward.originals p.Z.orig p.edge p.gs.data)
        (Reward.prices p.prepared p.key p.edge p.code p.ds.data p.gs.data))))

variable [Fintype G] [Fintype C]

def greatest (j : Fin n) :=
  univ.sup fun g => if p.check j.succ g then univ.sup (p.P.inc j g) else 0

theorem greatest_le (j : Fin n) : p.greatest j ≤ CutSize.largest p.X p.P j := by
  classical
  unfold greatest CutSize.largest
  apply Finset.sup_le
  intro g hg
  by_cases h : p.check j.succ g = true
  · have hh := ((p.checks _ _).mp h).1
    refine le_trans ?_ (Finset.le_sup (f := fun a => if p.P.graph.allowed j.succ a then
      univ.sup (p.P.inc j a) else 0) hg)
    simp [h,hh]
  · simp [h]

theorem greatest_path (j : Fin n) (y : Y) (c : C) :
    p.P.inc j (p.P.arc y j.succ) c ≤ p.greatest j := by
  have hh := (p.P.legal (p.P.arc y)).mpr ⟨y,rfl⟩
  have ha (k : Fin (n+1)) : p.check k (p.P.arc y k) = true :=
    (p.checks _ _).mpr ⟨hh.2.1 k,fun e => e.symm ▸ hh.1,fun e => e.symm ▸ hh.2.2.2⟩
  refine le_trans ?_ (Finset.le_sup (f := fun g => if p.check j.succ g then
    univ.sup (p.P.inc j g) else 0) (mem_univ (p.P.arc y j.succ)))
  simp only [ha,if_true]
  exact Finset.le_sup (f := p.P.inc j (p.P.arc y j.succ)) (mem_univ c)

noncomputable def canonicalData : Data Y C I D A n :=
  { p.X with
    g := CutSize.slots p.greatest
    hg := CutSize.slots_increasing _
    hg0 := CutSize.slots_zero _
    size := by
      intro y c i hi
      let j : Fin n := ⟨i,hi⟩
      change p.X.R y c (j.val+1) - p.X.R y c j.val ≤
        CutSize.slots p.greatest (j.val+1) - CutSize.slots p.greatest j.val
      have hh : p.X.R y c (j.val+1) = p.X.R y c j.val + p.P.inc j (p.P.arc y j.succ) c :=
        p.P.step y c j
      rw [CutSize.slots_step,hh]
      have := p.greatest_path j y c
      omega }

noncomputable def canonicalBase : Base (p.canonicalData.build p.ε) V G :=
  ⟨p.P.graph,p.P.arc,p.P.legal,p.P.inc,p.P.step⟩

noncomputable def canonical : Signed V G Y C I D A n :=
  { p with
    X := p.canonicalData
    P := p.canonicalBase
    models := ⟨p.models.query,p.models.cut,p.models.left,p.models.right,
      p.models.scale,p.models.score⟩
    reads := p.reads
    checks := p.checks }

theorem canonical_u : p.canonical.u = n + ∑ j, p.greatest j :=
  CutSize.slots_last p.greatest

theorem canonical_bound : p.canonical.u ≤ n + ∑ j, CutSize.largest p.X p.P j := by
  rw [canonical_u]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun j _ => p.greatest_le j)) _

end

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))

theorem canonicalPT (h : PT R x (fun i => (p i).rawInput)) :
    PT R x (fun i => (p i).canonical.input) := by
  unfold rawInput at h
  have t := slotsPT (fun i => (p i).layout) h.left
  have z := h.right.right.left
  exact h.left.pair (h.right.left.pair ((z.left.pair (t.pair z.right)).pair h.right.right.right))

end IntervalSums.Machine.Words.Signed
