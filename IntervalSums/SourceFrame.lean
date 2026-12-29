/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PatternRolesWatchMass
public import IntervalSums.RoleFixed

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing a family of simultaneous checks in the tuple catalogue

Only the ordinary tuple indexes the outer sum. The short header and
the common seed are already indices of the physical catalogue. The
verification transcript indexes local tests, never columns. Raw
queries can still use the eight reserved slots in each layer.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Flow Flow.System PatternRoles Layout
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P n r e h : ℕ} {Ω V R Y : Type}

structure Frame (m P e : ℕ) (Ω : Type) where
  Z : Type
  finite : Fintype Z
  atLayer : Fin e → Layer m P Ω Z
  truth : Ω → Z
  weight : ∀ z ω, (∏ b, (atLayer b).weight z ω) = if z = truth ω then 1 else 0

def watched (d : Watch m e P Ω Y) (H : PhysicalHeaders m)
    {roles : R ↪ Role m} {k : Distance m} (a : Origins P Ω roles k h)
    (c : Fin 16 ↪ Fin e) : Frame m P e Ω where
  Z := d.Transcript
  finite := d.finite
  atLayer := d.packed H a c
  truth := d.actual
  weight z ω := by
    refine Eq.trans (prod_congr rfl fun b _ => ?_) (d.product H z ω)
    exact a.weight c (d.background H)
      (fun u y x => d.checks.unused H _ _ (fun j => d.separate j u) y x) b z ω

structure Raw (n m P r : ℕ) (Ω : Type) where
  Q : Type
  key : Answer n m P r → Q
  ord : Q → Q → Prop
  read : Q → Answer n m P r → ℝ
  raw : Ω → Q → Answer n m P r
  addr : ∀ ω j, key (raw ω j) = j
  sorted : ∀ ω j k, ord j k → read j (raw ω j) ≤ read k (raw ω k)

def Raw.blank : Raw n m P r Ω :=
  ⟨_,id,fun _ _ => False,fun _ _ => 0,fun _ => id,fun _ _ => rfl,fun _ _ _ _ => le_rfl⟩

abbrev Headers (n m P r : ℕ) := ShortHeader.Family n m P r

structure CatalogueData (n m P r e : ℕ) (Ω V : Type) where
  choose : Ω → V → Headers n m P r
  frame : V → Context n m P r → Frame m P e Ω
  raw : V → Context n m P r → Fin e → Raw n m P r Ω

namespace CatalogueData
variable (d : CatalogueData n m P r e Ω V) [DecidableEq V] (x : Ω → Flow.Tree V)

def gate (v : V) (w : Context n m P r) (ω : Ω) : Prop :=
  0 < (x ω).count v ∧ w.1 = d.choose ω v

def data (v : V) (b : Fin e) (w : Context n m P r) :
    LocalData n P r Ω (family m) ((d.frame v w).atLayer b).H where
  Q := (d.raw v w b).Q
  key := (d.raw v w b).key
  ord := (d.raw v w b).ord
  read := (d.raw v w b).read
  raw := (d.raw v w b).raw
  source ω i := (((d.frame v w).atLayer b).atCell i).data.row ω
  mass ω := if d.gate x v w ω then 1 else 0
  addr := (d.raw v w b).addr
  sorted := (d.raw v w b).sorted
  nonneg _ := ite_nonneg zero_le_one le_rfl
  pos ω i := (((d.frame v w).atLayer b).atCell i).data.nonneg ω

def layout : Layout n m P r e Ω V where
  alloc _ _ _ := family m
  headers v b w := ((d.frame v w).atLayer b).H
  localData := d.data x

def view (v : V) (w : Context n m P r) (z : (d.frame v w).Z) :
    Section (d.layout x) where
  base := v
  header _ := w
  D b i := (((d.frame v w).atLayer b).atCell i).read z

theorem mass [NeZero e] (v : V) (w : Context n m P r) (z : (d.frame v w).Z) (ω : Ω) :
    (d.view x v w z).mass ω =
      if d.gate x v w ω ∧ z = (d.frame v w).truth ω then 1 else 0 := by
  change (∏ b, (if d.gate x v w ω then (1:ℝ) else 0) *
    ((d.frame v w).atLayer b).weight z ω) = _
  rw [prod_mul_distrib,(d.frame v w).weight]
  by_cases hg : d.gate x v w ω <;> simp [hg,NeZero.ne e]

end CatalogueData
end
end IntervalSums.Upper.NamedKey.GridFit
