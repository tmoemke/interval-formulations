/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReportRaw

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Evaluation of a selected address from the reserved arc -/
namespace IntervalSums.ReportRaw
open MixedService Machine Machine.Words CutGraph CutPaths CutLocal VectorLP
noncomputable section
namespace Raw
variable {V G I : Type} {n B : ℕ} [Fintype I] (p : Raw V G I n)

def request : Rational.Input G Unit I I n where
  query := id
  cut := p.X.b
  a := p.X.a
  b := p.X.b
  lev := p.source.prepared.lev
  resolution := p.source.prepared.resolution
  scale _ := p.scale
  w := p.μ
  orig _ _ := 0
  score _ _ _ := 0

def args (T : Tables Unit I) (i : I) (e : Letter G n B) :=
  Rational.coordinates p.request T e.1.val e.2.2.2 i

def argument (T : Tables Unit I) (i : I) (e : Letter G n B) : ℚ :=
  min 1 (max 0 (p.args T i e ((),false) + p.args T i e ((),true)))

theorem inside (T : Tables Unit I) (i : I) (e : Letter G n B) :
    p.argument T i e ∈ Set.Icc (0:ℚ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem report_eq (T : Tables Unit I) (i : I) (e : Letter G n B) :
    (p.value i (p.argument T i e) : ℝ) = p.X.report p.ε T i e := by
  rw [p.score_eq i _ (p.inside T i e)]
  have l : p.request.lev () i = CutParameters.level n (p.X.scale i) := by
    change CutDyadic.level n (p.scale i) = _
    rw [CutDyadic.level_eq,p.scale_eq]
  have r : p.request.resolution = CutParameters.resolution ((p.ε:ℝ)/2) :=
    (CutDyadic.resolution_eq p.source.ε).trans (congrArg _ p.accuracy)
  have s : (p.request.scale () i : ℝ) = p.X.scale i := p.scale_eq _
  have g : p.request.query i = i := rfl
  simp only [argument,args,Rational.coordinates,g,l,r,Bool.false_eq_true,if_false,if_true,
    Rat.cast_min,Rat.cast_max,Rat.cast_one,Rat.cast_zero,Rat.cast_add,Rat.cast_div,
    Rat.cast_natCast,s,MixedService.Input.report,clip]

def payload (B : ℕ) (T : Tables Unit I) : MixedPivot.Data p.X B p.ε T p.μR where
  requests := questions I
  name := p.key
  arc := p.edge
  ni := p.ki
  ai := p.ei
  weight := p.μ
  charge := p.charge T
  report i e := p.value i (p.argument T i e)
  hw _ := rfl
  hc := p.charge_eq T
  hr i e _ _ := p.report_eq T i e

end Raw

variable {ι : Type} {R n B : ι → ℕ} {x : ι → Tape}
    {V G I : ι → Type} [∀ i, Fintype (I i)]
    {p : (i : ι) → Raw (V i) (G i) (I i) (n i)}
    {T : (i : ι) → Tables Unit (I i)} {q : (i : ι) → I i}
    {e : (i : ι) → Letter (G i) (n i) (B i)}

def Evaluator (p : (i : ι) → Raw (V i) (G i) (I i) (n i)) :=
  ∀ {κ : Type} (ix : κ → ι) (q : (s : κ) → I (ix s)) (v : κ → ℚ),
    (∀ s, v s ∈ Set.Icc (0:ℚ) 1) →
    let a := fun s => Frame.encode ((p (ix s)).scoreCode (q s)) (ratField (v s))
    PT (fun s => (a s).length) a (fun s => ratField ((p (ix s)).value (q s) (v s)))

theorem Evaluator.pull (h : Evaluator p) {κ : Type} (idx : κ → ι) :
    Evaluator (fun j => p (idx j)) :=
  fun i q v e => h (idx ∘ i) q v e

theorem argument_pt (hl : ∀ i c j, (T i c j).length = 2^(B i))
    (hj : PT R x (fun i => ticks (e i).1.val))
    (hb : PT R x (fun i => book (p i).source (T i)))
    (hk : PT R x (fun i => (p i).key (q i)))
    (he : PT R x (fun i => Path.Counter.edgeName (p i).edge singleton.data (e i).2)) :
    PT R x (fun i => ratField ((p i).argument (T i) (q i) (e i))) := by
  unfold book Book.data at hb
  have g := Dyadic.vectorArguments (Z := fun i => (p i).request) (d := q)
    (v := fun i => (e i).2.2.2) (T := T)
    (fun i => Signed.ordered (p i).source.cs) (fun i => Signed.ordered (p i).source.qs)
    (fun i => (p i).source.ck_inj) (fun i => (p i).ki) hl hj
    (fun i => Nat.le_of_lt_succ (e i).1.isLt) hb.right.right.left hb.left
    hb.right.left hk he.right.right hb.right.right.right.left hb.right.right.right.right
  have a : PT R x (fun i => Frame.encode
      (ratField ((p i).args (T i) (q i) (e i) ((),false)))
      (ratField ((p i).args (T i) (q i) (e i) ((),true)))) := g.left
  exact (PT.const hj.input (ratField 1)).minRat
    ((PT.const hj.input (ratField 0)).maxRat (a.left.addRat a.right))

end
end IntervalSums.ReportRaw
