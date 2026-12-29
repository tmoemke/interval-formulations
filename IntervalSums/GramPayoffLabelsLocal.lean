/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketLabelsSubtree
public import IntervalSums.GramPayoffLabelsBand

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The local continuation used by the installed packet experiment
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed Signed.Gram Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k)

local notation "tupleAt" => PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W
set_option quotPrecheck false
local notation "projectAt" => (fun t : tupleAt => (t.1 : Choice P V k))
local notation "location" => PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "rolesAt" => fun c : location => Reserved (distances P V m c.1) (level P V c.1)
local notation "resAt" => fun (c : location) (r : rolesAt c) =>
  q (distances P V m c.1) (level P V c.1) r.val
local notation "marksAt" => fun (c : location) (r : rolesAt c) => Target.Record Z (resAt c r) r.val.2.2.val
set_option quotPrecheck true
variable (c : PacketKey (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
    (r : Reserved (distances P V m c.1) (level P V c.1))

def packetCurve (x : Flow.Tree tupleAt) : Target.Curve n (resAt c r / 2^r.val.1.val) :=
  subtreeCurve (P := P) (X := Ordinary.integerTable P V) (δ := ε/8) (H := V.H)
    (D := Scale.digits ε) (W := rules k) (x.map projectAt) (Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2)
    r.property.1) (Nat.two_pow_pos _))

local notation "curveAt" => packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn α
local notation "payAt" => bandScore (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α

variable {x x' y : Flow.Tree (PacketTuple (k := k) (m := m) (M := M) P V μ hμ weighted hn α W)}
    (hy : (TurnRead.base P V k).Accepted (y.map Prod.fst))
    (hx : x ∈ y.subtrees) (ht : x.top.1 = c.1) (hl : (src c.1).2 ≠ none)

include hk hy hx ht hl

theorem eval_packetCurve (z : marksAt c r)
    (ha : (src c.1).1.lo ≤ Target.pos P z ∧ Target.pos P z ≤ (src c.1).1.hi) :
    payAt c r (curveAt c r x) z =
      Target.band P (Scale.levels P V) weight r.val.2.1
        (Target.bucket (resAt c r) (height (level P V c.1) r.val)
          (rank (y.map projectAt) (Target.pos P z))) z := by
  have he : (x.map projectAt).top = c.1 := (Flow.Tree.map_top _ _).trans ht
  have hk' : r.val.1.val ≤ k :=
    r.property.1.trans ((common_le _ _ _).trans ((Nat.le_add_right _ _).trans hk))
  have hm : 0 < resAt c r / 2^r.val.1.val :=
    Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) r.property.1) (Nat.two_pow_pos _)
  have heval := eval_subtreeCurve (Scale.levels P V) weight r.val.2.1 hy
    (Flow.Tree.map_mem_subtrees projectAt hx) (by rwa [he])
    (q := resAt c r) (Nat.pow_dvd_pow _ r.property.1) hk' hm z (by rwa [he])
  rw [he] at heval
  exact heval

omit hk hy hx ht hl in
private theorem band_transport {a b d e g j : ℕ} {p p' : Pattern}
    (R : Fin (n+1) → ℕ) {z : Target.Record Z a d} {z' : Target.Record Z b e}
    (ha : a = b) (hd : d = e) (hg : g = j) (hp : p = p') (hz : HEq z z') :
    Target.band P (Scale.levels P V) weight p (Target.bucket a g (R (Target.pos P z))) z =
      Target.band P (Scale.levels P V) weight p' (Target.bucket b j (R (Target.pos P z'))) z' := by
  subst b e j p'
  rw [eq_of_heq hz]

theorem eval_packetCurve_eq (c' : location) (r' : rolesAt c')
    (hx' : x' ∈ y.subtrees) (ht' : x'.top.1 = c'.1) (hl' : (src c'.1).2 ≠ none)
    (hq : resAt c r = resAt c' r') (hb : r.val.2.2.val = r'.val.2.2.val)
    (hh : height (level P V c.1) r.val = height (level P V c'.1) r'.val)
    (hp : r.val.2.1 = r'.val.2.1)
    (z : marksAt c r) (z' : marksAt c' r') (hz : HEq z z')
    (ha : (src c.1).1.lo ≤ Target.pos P z ∧ Target.pos P z ≤ (src c.1).1.hi)
    (ha' : (src c'.1).1.lo ≤ Target.pos P z' ∧ Target.pos P z' ≤ (src c'.1).1.hi) :
    payAt c r (curveAt c r x) z = payAt c' r' (curveAt c' r' x') z' := by
  rw [eval_packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk c r hy hx ht hl z ha,
    eval_packetCurve (k := k) (m := m) (M := M) P V μ hμ weighted hn weight α hk c' r' hy hx' ht' hl' z' ha']
  exact band_transport P V weight _ hq hb hh hp hz

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
