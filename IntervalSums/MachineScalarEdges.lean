/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The tape record for the children of a scalar rule -/
namespace IntervalSums.Machine.ScalarRaw
open TreeDP Protocol
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def childRecord {U B : Type} (e : U → Tape) (f : B → Tape)
    (s : U) (t a b : Option B) (v : Flow.Branch U) :=
  let keys := pairKey e (Catalog.opt f)
  let d := Decorated.pair a b v
  Frame.encode [binary d] (Frame.encode [nonempty d]
    (Frame.encode (keys (left (s,t) d)) (keys (right (s,t) d))))

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}

theorem children {U B : ι → Type} {u : (i : ι) → U i} {e : (i : ι) → U i → Tape}
    {f : (i : ι) → B i → Tape} {t a b : (i : ι) → Option (B i)}
    {v : (i : ι) → Flow.Branch (U i)}
    (hs : PT R x (fun i => e i (u i)))
    (ht : PT R x (fun i => Catalog.opt (f i) (t i)))
    (ha : PT R x (fun i => Catalog.opt (f i) (a i)))
    (hb : PT R x (fun i => Catalog.opt (f i) (b i)))
    (hv : PT R x (fun i => Catalog.branch (e i) (v i))) :
    PT R x (fun i => childRecord (e i) (f i) (u i) (t i) (a i) (b i) (v i)) := by
  have src := hs.pair ht
  have j := PT.const hs.input [true]
  have k := PT.const hs.input [false]
  apply hv.byBranch
  · intro κ ix he
    exact ((k.pair (k.pair (src.pair src))).pull ix).eq
      (by intro i; rw [Function.comp_apply,he]; rfl)
  · intro κ ix s he h
    exact ((k.pull ix).pair ((j.pull ix).pair ((src.pull ix).pair (h.pair (ha.pull ix))))).eq
      (by intro i; rw [Function.comp_apply,he]; rfl)
  · intro κ ix s r he h g
    exact ((j.pull ix).pair ((j.pull ix).pair ((h.pair (ha.pull ix)).pair (g.pair (hb.pull ix))))).eq
      (by intro i; rw [Function.comp_apply,he]; rfl)

namespace Request
variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)
    [Fintype I] [Nonempty I] [Fintype Z]
open scoped Classical

noncomputable def scalar : Scalar n p.cache.height (Enumerate.bits p.ε) (Enumerate.depth p.ε)
    S A I Z where
  P := p.P
  X := p.units
  δ := ((p.ε/2/8:ℚ):ℝ)
  W := Enumerate.localRules p.P (p.d.prepared p.ε p.qs p.hn p.he p.h1).L
    (fun z => p.w z) (Enumerate.depth p.ε) (p.fees.field (Enumerate.depth p.ε))
  hD := Enumerate.bits_pos p.he p.h1
  s := p.ss
  a := p.aa
  judge := p.fees.coords.judge p.units (p.ε/2/8) (Enumerate.depth p.ε) (p.fees.field _)
  roots := Enumerate.roots p.units (p.ε/2/8) (Enumerate.depth p.ε) (p.fees.field _)
  f := Enumerate.cost p.c (p.fees.price _)
  key := Catalog.source p.sk
  label := p.ak
  unique := Catalog.source_inj p.sk_inj

def accept (v : p.Choice) := p.scalar.system.G.root (v.1.1,v.2.1)

noncomputable def production (v : p.Choice) :=
  Frame.encode (field v.1.1.order) (Frame.encode (p.scalar.key (v.1.1,v.2.1))
    (Frame.encode [ScalePT.bit (p.accept v)] (Frame.encode (ratField (p.total v))
      (Frame.encode (table mark (marks p.ak v.1.2.1))
        (childRecord (Catalog.state p.sk) Catalog.tag v.1.1 v.2.1 v.2.2.1 v.2.2.2 v.1.2.2)))))

abbrev ProdType := Decorated.Tuple p.P p.units (((p.ε/2/8):ℚ):ℝ)
  p.cache.height (Enumerate.bits p.ε) p.scalar.W

theorem production_eq (t : p.ProdType) :
    p.production (Enumerate.eraseTuple t) = p.scalar.system.rule t := by
  have ha : ScalePT.bit (p.accept (Enumerate.eraseTuple t)) = p.scalar.system.accepts t :=
    decide_eq_decide.mpr Iff.rfl
  have ht : p.total (Enumerate.eraseTuple t) = p.scalar.system.price t := by
    change p.linear (Ordinary.move (Decorated.base t)) +
      p.adjustment (Decorated.src t).1 (Decorated.src t).2 =
        Enumerate.cost p.c (p.fees.price _) t
    unfold Enumerate.cost
    cases Ordinary.move (Decorated.base t) <;> cases (Decorated.src t).2 <;> rfl
  rw [production,ha,ht]
  rfl

end Request
end IntervalSums.Machine.ScalarRaw
