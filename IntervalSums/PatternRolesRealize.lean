/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesExperiment
public import IntervalSums.PairRealization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Simultaneous edge laws for a parallel experiment

An edge specifies its own finite family of roles, with a possibly
different alphabet for each role. The tuple routes those roles to
distinct local draws on each port. Each port can make its own choice
of injection. In particular different ports can use the same local
draw, with all dependencies between its three lists preserved.

Only the individual probabilities of the reported symbols have to
agree with the common edge laws. The product law on each complete
edge follows from the injection at that port.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical Finset Flow Flow.System GridFit Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

/-- The state alphabet and the encoding of fixed information on each
edge are chosen independently of the distribution on the roles. -/
structure EdgeFormat (U D : Type) where
  I : U → Type
  finite : ∀ u, Fintype (I u)
  eq : ∀ u, DecidableEq (I u)
  X : ∀ u, I u → Type
  values : ∀ u j, Fintype (X u j)
  encode : ∀ u, (∀ j, X u j) → D

attribute [local instance] EdgeFormat.finite EdgeFormat.eq EdgeFormat.values

variable {m e n P r h : ℕ} {R Ω J U V D M : Type}
    {L : Layout n m P r e Ω J}

def EdgeFormat.state (E : EdgeFormat U D) (edge : ∀ u j, Law (E.X u j))
    (hn : ∀ u j, (edge u j).Normal) (u : U) : Roles (U × D) where
  I := E.I u
  finite := E.finite u
  eq := E.eq u
  X := E.X u
  values := E.values u
  draw := edge u
  normal := hn u
  encode y := (u,E.encode u y)

namespace Parallel
variable {s : Section L} {roles : R ↪ Role m} {c : Fin 16 ↪ Fin e}
    {k : Distance m} (p : Parallel s roles c k h)

abbrev Storage (j : R) (A : Type) :=
  Store A (p.X j) (p.I j) (p.C j) (q k h (roles j)) (roles j).1.val (roles j).2.2.val

structure Routing (G : System U V) (w : V) (E : EdgeFormat U D) where
  role : ∀ i u, G.port w i = some u → E.I u ↪ R
  store : ∀ i u (hu : G.port w i = some u) j, p.Storage (role i u hu j) (E.X u j)

abbrev pair (ω : Ω) (j : R) :=
  Draw.pairTruth (grid_at c k h _ (p.active j) false) (grid_at c k h _ (p.active j) true)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j false ω)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j true ω)
    (p.cut j false) (p.cut j true) (p.order j)

abbrev code (ω : Ω) (j : R) :=
  Draw.pairCode (grid_at c k h _ (p.active j) false) (grid_at c k h _ (p.active j) true)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j false ω)
    (values (s := s) (k := k) (c := c) (h := h) (roles := roles) j true ω)
    (p.cut j false) (p.cut j true)

variable {p} {G : System U V} {w : V} {E : EdgeFormat U D}
    (d : p.Routing G w E) (blank : D) (privateData : p.All → (∀ j, p.Record j) → M)

namespace Routing

def presentTag (i : Port) (u : U) (hu : G.port w i = some u)
    (y : ∀ j, p.Record j) : D :=
  E.encode u (fun j => (d.store i u hu j).tag (y (d.role i u hu j)) i)

def tag (y : ∀ j, p.Record j) (i : Port) : D :=
  if he : ∃ u, G.port w i = some u then d.presentTag i he.choose he.choose_spec y else blank

theorem tag_at (y : ∀ j, p.Record j) (i : Port) (u : U) (hu : G.port w i = some u) :
    d.tag blank y i = d.presentTag i u hu y := by
  have he : ∃ v, G.port w i = some v := ⟨u,hu⟩
  rw [tag,dif_pos he]
  have aux (v : U) (hv : G.port w i = some v) :
      d.presentTag i v hv y = d.presentTag i u hu y := by
    obtain rfl := Option.some.inj (hv.symm.trans hu)
    rfl
  exact aux _ he.choose_spec

def encode (z : p.All) (y : ∀ j, p.Record j) :=
  Ports.make w (d.tag blank y) (privateData z y)

theorem port (z : p.All) (y : ∀ j, p.Record j) (i : Port) (u : U)
    (hu : G.port w i = some u) :
    (Ports.system G D M).port (d.encode blank privateData z y) i =
      some (u,d.presentTag i u hu y) := by
  rw [encode,Ports.present G hu,d.tag_at blank y i u hu]

end Routing

variable (p)
    [∀ j, Fintype (p.X j)] [∀ j, Fintype (p.I j)] [∀ j, DecidableEq (p.I j)]
    [∀ j, Fintype (p.C j)] [∀ j, DecidableEq (p.C j)]
    [∀ j b, Nonempty (p.I j ↪ Child (q k h (roles j)) (roles j).1.val (roles j).2.2.val b)]
    (μ : R → Law Bool) (v : ∀ j, Bool → Law (p.X j))
    (hμ : ∀ j, (μ j).Normal) (hv : ∀ j b, (v j b).Normal)

def draws (j : R) : Law (p.One j) :=
  Draw.experiment (μ j) (v j) (q k h (roles j)) (roles j).1.val (roles j).2.2.val

include hμ hv

omit [∀ j, Fintype (p.X j)] in
theorem draws_normal (j : R) : (p.draws μ v j).Normal :=
  Draw.experiment_normal (μ j) (v j) _ _ _ (hμ j) (hv j)

theorem report_avg (ω : Ω) (j : R) {A : Type} (a : p.Storage j A) (i : Port) (f : A → ℝ) :
    (p.draws μ v j).avg (fun z => f (a.tag (p.pair ω j z) i)) =
      (a.report (μ j) (v j) (p.code ω j) i).avg f :=
  a.marginal (μ j) (v j) _ _ _ _ _ _ (p.order j) (hμ j) (hv j) i f

omit hμ hv

private theorem eq_of_symbols {A : Type} [Fintype A] (a b : Law A)
    (h : ∀ x, a.avg (fun y => if y = x then 1 else 0) =
      b.avg (fun y => if y = x then 1 else 0)) (f : A → ℝ) :
    a.avg f = b.avg f := by
  have he (c : Law A) :
      c.avg f = ∑ x, f x * c.avg (fun y => if y = x then 1 else 0) := by
    rw [← c.avg_weighted_sum]
    exact c.avg_congr fun _ _ => by simp [mul_ite]
  rw [he a,he b]
  exact sum_congr rfl fun x _ => congrArg (f x * ·) (h x)

namespace Routing

variable {p} [Fintype R] [DecidableEq R]
    (other : ∀ b i, p.All → s.At b i) (raw : ∀ b, p.All → s.Raw b)
    (ω : Ω) (edge : ∀ u j, Law (E.X u j)) (hn : ∀ u j, (edge u j).Normal)

/-- Only compare the probability of one symbol of one role at a time. -/
def Matches : Prop :=
  ∀ i u (hu : G.port w i = some u) j (x : E.X u j),
    let a := d.role i u hu j
    ((d.store i u hu j).report (μ a) (v a) (p.code ω a) i).avg
      (fun y => if y = x then 1 else 0) =
    (edge u j).avg (fun y => if y = x then 1 else 0)

/-- One experiment realizes the prescribed product marginal on every
present port. The private payload may retain the entire local draw. -/
def realize (agree : d.Matches μ v ω edge) :
    (p.experiment other raw (p.draws μ v) (p.draws_normal μ v hμ hv)
      (fun z y => some (d.encode blank privateData z y))).Realization
      (Ports.erase G D M) ω w (E.state edge hn) where
  build z := d.encode blank privateData z (p.truth ω z)
  correct := p.realized other raw (p.draws μ v) (p.draws_normal μ v hμ hv)
    (fun z y => some (d.encode blank privateData z y)) ω
    (fun z => d.encode blank privateData z (p.truth ω z)) (fun _ _ => rfl)
  projects _ _ := rfl
  uses i u hu := {
    role := d.role i u hu
    read := fun j z => (d.store i u hu j).tag (p.pair ω (d.role i u hu j) z) i
    marginal := fun j f =>
      (p.report_avg μ v hμ hv ω (d.role i u hu j) (d.store i u hu j) i f).trans
        (eq_of_symbols _ (edge u j) (agree i u hu j) f)
    keeps := fun _ _ => d.port blank privateData _ _ i u hu }

include hμ hv in
theorem port_test (agree : d.Matches μ v ω edge) (i : Port) (f : U × D → ℝ) :
    (p.experiment other raw (p.draws μ v) (p.draws_normal μ v hμ hv)
      (fun z y => some (d.encode blank privateData z y))).choices.test ω
      (fun t => ((Ports.system G D M).port t i).elim 0 f) =
    s.mass ω * (G.port w i).elim 0 (fun u => ((E.state edge hn u).law).avg f) := by
  let a := d.realize blank privateData μ v hμ hv other raw ω edge hn agree
  exact (a.test _).trans (congrArg (s.mass ω * ·) (a.localDraw.port i f))

end Routing
end Parallel

namespace Schedule
open Decorated

variable {H A K : ℕ} {Y S F Z B : Type} {Q : Instance n Y S F Z}
    (d : Schedule Q H A m B)
    (symbols : ∀ u, d.Incoming u → Type) [∀ u j, Fintype (symbols u j)]
    (write : ∀ u, (∀ j, symbols u j) → D)

def format : EdgeFormat (State n H A S B) D where
  I := d.Incoming
  finite _ := inferInstance
  eq _ := inferInstance
  X := symbols
  values := inferInstance
  encode := write

/-- On an occupied decorated tuple the schedule itself supplies all
three injections. This remains valid when a port has no incoming roles. -/
def routing {X : Fin n → Y → ℕ} {δ : ℝ} {W : Rules B}
    {turn : B → Fin (2^K)} {s : State n H A S B}
    {t : Tuple Q X δ H A W} [DecidableEq (Tuple Q X δ H A W)]
    {x : Flow.Tree (Tuple Q X δ H A W)}
    (hK : m + Full.cap m ≤ K) (hw : TurnRead.Carries W turn)
    (hd : d.distances = distancesAt m turn) (hx : (grammar Q X δ H A W).Valid s x)
    (ht : 0 < x.count t) {view : Section L} {c : Fin 16 ↪ Fin e}
    (p : Parallel view (d.index (src t)) c (d.distances (src t)) (src t).1.level.val)
    (store : ∀ i u (hu : (grammar Q X δ H A W).port t i = some u) j,
      p.Storage (d.atPort hK hw hd hx ht i hu j) (symbols u j)) :
    p.Routing (grammar Q X δ H A W) t (d.format symbols write) where
  role i _ hu := d.atPort hK hw hd hx ht i hu
  store := store

end Schedule
end
end IntervalSums.Upper.NamedKey.PatternRoles
