/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairWire
public import IntervalSums.PatternRolesRealize
public import IntervalSums.RoleDeletion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Keeping both outgoing states for all computations

At a fixed tuple and verification context, the two outgoing states
are functions of the outgoing lists. The private payload can retain all
three lists. A test on the retained states need not factor over roles.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles.Parallel
open Classical Flow Flow.System GridFit GridFit.Draw Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m e n P r h : ℕ} {R Ω J U V D M : Type}
    {L : Layout n m P r e Ω J} {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

abbrev Out (j : R) :=
  Place (q k h (roles j)) (roles j).1.val (roles j).2.2.val →
    PairMarked (p.X j) (q k h (roles j)) (roles j).2.2.val

abbrev Pick (j : R) :=
  p.I j ↪ Place (q k h (roles j)) (roles j).1.val (roles j).2.2.val

namespace Routing
variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)

def emit (y : ∀ j, p.Out j) (b : Bool) : D :=
  if he : ∃ u, G.port w (Wire.side b) = some u then
    E.encode he.choose (fun i =>
      (d.store _ _ he.choose_spec i).output b
        (fun r => y (d.role _ _ he.choose_spec i) ⟨b,r⟩))
  else blank

theorem emit_tag (y : ∀ j, p.Record j) (b : Bool) :
    d.tag blank y (Wire.side b) = d.emit blank (fun j => (y j).children) b := by
  cases b <;> rfl

end Routing

variable [Fintype R] [DecidableEq R]
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)

abbrev selectors (j : R) :=
  Sample.selections (Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val) (p.I j) (μ j)

include hμ hv in
theorem delete (ω : Ω) (a : R) (f : p.Pick a → ℝ) (g : (∀ j, p.Out j) → ℝ) :
    (Law.together (p.draws μ v)).avg
      (fun z => f (z a).sel * g (fun j => (p.truth ω z j).children)) =
      (p.selectors μ a).avg f * (Law.together (p.draws μ v)).avg
        (fun z => g (fun j => (p.truth ω z j).children)) := by
  refine Law.delete_one (p.draws μ v) a (Y := p.Out)
    (fun j x => (p.pair ω j x).children) (p.draws_normal μ v hμ hv a)
    (fun z => f z.sel) _ ?_ g
  exact Draw.paired_selection _ _ _ _ _ _ (p.order a) (μ a) (v a) (hμ a) (hv a) f


namespace Routing
variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D)
    (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    (privateData : p.All → (∀ j, p.Record j) → M)

/-- The retained key sees both outgoing tags and the ordinary tuple.
A fixed verification context can be included in the test. -/
def retain (t : Ports.Tuple V D M) := (t.1,t.2.2.1,t.2.2.2.1)

def choices (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal) :=
  (p.experiment other raw (p.draws μ v) (p.draws_normal μ v hμ hv)
    (fun z y => some (d.encode blank privateData z y))).choices

include hμ hv in
theorem kept (ω : Ω) (a : R) (read : M → p.Pick a)
    (hr : ∀ z y, read (privateData z y) = (z a).sel) (f : p.Pick a → ℝ)
    (g : V × D × D → ℝ) :
    let T := d.choices μ v blank other raw privateData hμ hv
    T.test ω (fun t => f (read t.2.2.2.2) * g (retain t)) =
      (p.selectors μ a).avg f * T.test ω (fun t => g (retain t)) := by
  dsimp only [choices]
  rw [Parallel.test,Parallel.test]
  let K := fun y => g (w,d.emit blank y false,d.emit blank y true)
  have he (z : p.All) :
      g (retain (d.encode blank privateData z (p.truth ω z))) =
        K (fun j => (p.truth ω z j).children) := rfl
  have hf (z : p.All) :
      read (d.encode blank privateData z (p.truth ω z)).2.2.2.2 = (z a).sel := hr _ _
  simp only [Option.elim_some,he,hf]
  rw [p.delete μ v hμ hv ω a f K,mul_left_comm]

end Routing
end
end IntervalSums.Upper.NamedKey.PatternRoles.Parallel
