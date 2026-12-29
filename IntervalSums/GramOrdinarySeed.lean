/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOrdinaryMarkTransfer
public import IntervalSums.PacketTruthfulSeed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the common seed from an assignment

The seed may be carried in any label field of the enlarged tuple.
To identify its law at the root, it suffices to know its value on
each occupied local experiment. The other tuple marginals determine
which experiments are counted at the root.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan
open Classical Finset Flow Flow.System Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.ExpandedPositions Direct Enlarged

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option quotPrecheck false

noncomputable section

private theorem projected_root {S T U V : Type} {H : System S T} {G : System U V}
    (p : Projection H G) (hg : G.RootsSeparate) (f : T → ℝ)
    {s : S} {x : Flow.Tree T} (hx : H.Valid s x) :
    x.total (fun t => if G.root (G.src (p.tuple t)) then f t else 0) =
      if G.root (p.state s) then f x.top else 0 := by
  induction hx with
  | leaf => simp only [Flow.Tree.total,Flow.Tree.top,p.src]
  | @unary t q h _ _ ih =>
    have hn : ¬ G.root (p.state q) := fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; rfl)
    rw [Flow.Tree.total,ih,if_neg hn,add_zero,p.src]
    rfl
  | @split t q r h _ _ _ _ ih ih' =>
    have hn : ¬ G.root (p.state q) :=
      fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; exact Or.inl rfl)
    have hn' : ¬ G.root (p.state r) :=
      fun hr => hg (p.tuple t) _ hr (by rw [p.kids,h]; exact Or.inr rfl)
    rw [Flow.Tree.total,ih,ih',if_neg hn,if_neg hn',add_zero,add_zero,p.src]
    rfl

attribute [local instance] states labels eqU eqT

variable {n k m M : ℕ} {S A I Z : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    [Fintype (Choice P V k)] [DecidableEq (Choice P V k)] [Fintype (Legal (base P V k))]
    {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i} {mode : EndpointMode} {hn : 0 < n}
    (L : PacketPlan (k := k) P V μ hμ mode hn m M)
    (a : Layout.Assignment L.proj (fun ω : Legal (base P V k) => ω.val) L.draws
      (PhysicalSeeds m M))

local notation "Tuple" => Choice P V k
local notation "uniform" => Law.uniform (PhysicalSeeds m M)
local notation "G₀" => base P V k
local notation "proj" => L.proj.tuple

theorem uniformSeed_of_assignment (label : L.T → PhysicalSeeds m M)
    (hu : a.seed = uniform)
    (hl : ∀ ω v hv b, (a.localDraw ω v hv b).all.law.Supports (fun t => label t = b)) :
    L.UniformSeed (fun x => label x.top) := by
  intro ω f
  let root (v : Tuple) := (G₀).root ((G₀).src v)
  let score (t : L.T) := if root (proj t) then f (label t) else 0
  let g (v : Tuple) := if root v then (uniform).avg f else 0
  have he (v : Tuple) : (L.draws v).test ω score = ω.val.count v * g v := by
    refine (a.local_test ω v score (fun b => if root v then f b else 0) ?_).trans ?_
    · intro hv b
      let d := a.localDraw ω v hv b
      refine Eq.trans ?_ (d.all.law.avg_const d.all.unit _)
      refine d.all.law.avg_congr fun j hj => ?_
      dsimp only [score]
      rw [d.projects j hj,hl ω v hv b j hj]
    rw [hu]
    by_cases h : root v
    · simp only [g,if_pos h]
    simp only [g,if_neg h,Law.avg_const _ (Law.uniform_normal _)]
  let A := L.edges.feasible ω
  rw [A.law.avg_congr (g := Flow.Tree.total score) ?_,L.edges.occurrence]
  · simp_rw [he]
    rw [Flow.Tree.reconstruct]
    exact (ω.property.2.sum_root_test (TurnRead.separated _) (fun _ => (uniform).avg f)).trans
      (if_pos ω.property.1)
  intro j hj
  have hx := A.supports j hj
  exact ((projected_root L.proj (TurnRead.separated _) (fun t => f (label t)) hx.2).trans
    (if_pos (L.proj.root _ hx.1))).symm

end
end IntervalSums.TurnRead.Physical.Build.Closed.PacketPlan
