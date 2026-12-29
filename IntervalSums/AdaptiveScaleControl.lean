/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleCompile
public import IntervalSums.AdaptiveScaleEndpoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable scale changes and the cap test

The number of permitted levels K is read from the previous profile.
The state contains neither true loads nor a list of positions. On
overflow the machine returns a rejection bit. The other fields of a
rejected record are irrelevant. A restriction keeps the scale unchanged.
-/
namespace IntervalSums.AdaptiveScale
open Machine

structure Command where
  n : ℕ
  a : ℕ
  m : ℕ
  rise : Bool
  L : ℚ
  δ : ℚ
  s : ℚ
  t : ℚ
  inc : Increment

namespace Command

def tape (v : Command) :=
  Frame.encode (field v.m) (Frame.encode (Frame.encode (field v.a) (field v.n))
    (Frame.encode (Frame.encode (ratField v.L) (ratField v.δ))
      (Frame.encode (Frame.encode (ratField v.s) (ratField v.t))
        (Frame.encode [v.rise] v.inc.tape))))

def child (v : Command) (c : Code) := c.slice v.a v.m v.n

def raised (v : Command) (c : Code) :=
  update v.m c.left.length v.L v.δ v.s v.t (v.child c) v.inc

def result (v : Command) (c : Code) :=
  if v.rise then v.raised c else v.child c

def peak (v : Command) (c : Code) :=
  max ((Side.mk (v.child c).left v.inc.left v.inc.minus).value v.L v.δ v.s v.t 0)
    ((Side.mk (v.child c).right v.inc.right v.inc.plus).value v.L v.δ v.s v.t 0)

def reject (v : Command) (c : Code) :=
  if v.rise then (if 0 < v.m then decide (c.left.length < v.peak c) else false)
  else false

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {v : ι → Command} {c : ι → Code}

theorem pt (hv : PT R x (fun i => (v i).tape)) (hc : PT R x (fun i => (c i).tape)) :
    PT R x (fun i => [(v i).reject (c i)]) ∧
    PT R x (fun i => ((v i).result (c i)).tape) := by
  unfold tape at hv
  have hn := hv.left
  have h := hv.right.right
  have hl := h.left.left
  have hd := h.left.right
  have hs := h.right.left.left
  have ht := h.right.left.right
  have hr := h.right.right.left
  have hi := h.right.right.right
  have hchild : PT R x (fun i => ((v i).child (c i)).tape) :=
    slice_pt hc hv.right.left.left hn hv.right.left.right
  unfold Code.tape sequence at hc
  have hk := hc.left.size
  have hh := update_pt hchild hi hl hd hs ht hn hk
  refine ⟨?_,(hr.ite hh hchild).eq (fun i => by cases he : (v i).rise <;> simp [he,result,raised])⟩
  have hz : PT R x (fun _ => field 0) := PT.const hv.input _
  have hf : PT R x (fun _ => [false]) := PT.const hv.input _
  unfold Increment.tape at hi
  unfold Code.tape at hchild
  have a : PT R x (fun i =>
      (Side.mk ((v i).child (c i)).left (v i).inc.left (v i).inc.minus).tape) :=
    hchild.left.pair hi.left
  have b : PT R x (fun i =>
      (Side.mk ((v i).child (c i)).right (v i).inc.right (v i).inc.plus).tape) :=
    hchild.right.pair hi.right
  have hp := (value_pt a hl hd hs ht hz).maxNat (value_pt b hl hd hs ht hz)
  apply (hr.ite ((hz.ltNat hn).ite (hk.countNat.ltNat hp) hf) hf).eq
  intro i
  cases he : (v i).rise <;> by_cases hm : 0 < (v i).m <;> simp [he,hm,reject,peak]

variable {W : ℕ} {B : ℚ} {op : Command} {z : Code}
    {y : Profile op.n} {u : Fin op.n → ℚ}

theorem restrict (hi : op.a + op.m ≤ op.n)
    (h : Branch op.L op.δ W op.s y u)
    (hc : z.represents ⌊B/op.δ⌋₊ y) :
    let σ := interval op.a hi
    Branch op.L op.δ W op.s (y.restrict σ) (u ∘ σ) ∧
    (op.child z).represents ⌊B/op.δ⌋₊ (y.restrict σ) :=
  ⟨h.restrict _ (interval_mono _ hi),Code.restrict hc hi⟩

theorem same (hi : op.a + op.m ≤ op.n)
    (h : Branch op.L op.δ W op.s y u)
    (hc : z.represents ⌊B/op.δ⌋₊ y) (hs : op.rise = false) :
    let σ := interval op.a hi
    Branch op.L op.δ W op.s (y.restrict σ) (u ∘ σ) ∧
    op.reject z = false ∧
    (op.result z).represents ⌊B/op.δ⌋₊ (y.restrict σ) := by
  have hh := restrict hi h hc
  exact ⟨hh.1,by simp [reject,hs],by simpa [result,hs] using hh.2⟩

/-- On every accepted change the encoded child represents the exact
rounded profile. The flag checks the untruncated heights at the two
outer positions, which suffice by monotonicity. -/
theorem next (hi : op.a + op.m ≤ op.n)
    (h : Branch op.L op.δ W op.s y u)
    (hc : z.represents ⌊B/op.δ⌋₊ y) (hs : op.rise = true)
    (hl : 0 < op.L) (hd : 0 < op.δ) (ht : 2*op.s ≤ op.t) (hB : 0 ≤ B)
    (r : Reports op.m W) (d : Extra ℚ op.m) (ha : op.inc.agrees r d) :
    let σ := interval op.a hi
    let x := change op.L op.δ op.s op.t (y.restrict σ) r d
    Branch op.L op.δ W op.t x (charge op.L op.s (u ∘ σ) r d) ∧
    (op.reject z = false ↔ Fits op.δ op.t B x) ∧
    (op.reject z = false → (op.result z).represents ⌊B/op.δ⌋₊ x) := by
  intro σ x
  obtain ⟨hg,hz⟩ := restrict hi h hc
  have hh := hg.step ht r d
  have hp : Fits op.δ op.t B x ↔ op.m = 0 ∨ op.peak z ≤ ⌊B/op.δ⌋₊ := by
    apply fits_iff (hh.ordered hl hd) hd hh.positive hB
    · intro i he
      simp only [← he,Side.value,hz.1.exact,ha.1,ha.2.2.1,change]
    · intro i he
      simp only [← he,Side.value,hz.2.exact,ha.2.1,ha.2.2.2,change,Function.comp_apply]
  have ok : op.reject z = false ↔ Fits op.δ op.t B x := by
    rw [hp]
    by_cases hm : 0 < op.m
    · simp [reject,hs,hm,hc.1.length,hm.ne']
    · simp [reject,hs,Nat.eq_zero_of_not_pos hm]
  refine ⟨hh,ok,fun he => ?_⟩
  rw [result,if_pos hs,raised,hc.1.length]
  exact hg.update_correct hl hd ht r d hz ha (ok.mp he)

end Command
end IntervalSums.AdaptiveScale

