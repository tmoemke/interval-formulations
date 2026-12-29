/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ServiceDPTask

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Corollary 18 on four tapes

The finite control is independent of the graph, requests, grammar, names
and numerical parameters. The time bound includes accumulation of exact
rational prices and writing out all selected arc and request names.
-/
namespace IntervalSums.ServiceDP.Task
open MixedPivot Adaptive.Cap Machine Machine.Multitape Machine.SumProgram
noncomputable section

def Tapes (charge : Task → ℕ) (src : Task → Tape) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ v : Task,
    let tm := compile p.machine
    let init := setup (p.start, streams (src v) [])
    let T := (charge v + 2)^k
    (∀ η, v.Hyp η → v.guarantee η) ∧
    ∃ j ≤ T, ∃ q, tm.Halts j init (setup (q,streams v.output [])) ∧
      ∀ a ≤ j, ∀ b, tm.run a init = some b →
        space b.2 ≤ (src v).length + 4*T + 4

/-- Use a small index type of input/output pairs together with their
resource bounds. This gives one control simultaneously for all types of
state, letter, graph vertex, graph arc and request. -/
theorem uniform {charge : Task → ℕ} {src : Task → Tape}
    (h : ∀ {ι : Type} (F : ι → Task),
      PT (fun i => charge (F i)) (fun i => src (F i)) (fun i => (F i).output)) :
    Tapes charge src := by
  let pack := fun v => (src v,v.output,charge v)
  let J := {a : Tape × Tape × ℕ // ∃ v, pack v = a}
  let F : J → Task := fun a => Classical.choose a.property
  obtain ⟨p,k,run⟩ := (h F).tapes
  refine ⟨p,k,fun v => ⟨fun _ hv => v.correct hv,?_⟩⟩
  let j : J := ⟨pack v,v,rfl⟩
  have he : pack (F j) = pack v := Classical.choose_spec j.property
  obtain ⟨e₁,e₂,e₃⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
  simpa only [e₁,e₂,e₃] using run j

/-- Polynomial time in the actual sparse product tape plus 2n+m.
The output contains the optimizing witness or the infeasibility bit. -/
theorem tapes : Tapes cost input := by
  apply uniform
  intro ι F
  have b := Bound.base (fun i => (F i).cost)
  exact pt (F := F) (PT.id (b.mono (fun _ => Nat.le_add_right _ _)))
    (b.mono (fun _ => Nat.le_add_left _ _))

def raw (v : Task) := Frame.encode v.book.input (v.graph.input v.book.ak)
def size (v : Task) := (v.raw.length + 2^bits v.C.P) + v.limit

theorem raw_pt {ι : Type} {R : ι → ℕ} {x : ι → Tape} {F : ι → Task}
    (h : PT R x (fun i => (F i).raw))
    (p : Bound R (fun i => 2^bits (F i).C.P))
    (b : Bound R (fun i => (F i).limit)) :
    PT R x (fun i => (F i).output) :=
  pt (F := F) (Book.product_pt (B := fun i => (F i).book)
    (D := fun i => (F i).graph) 3 h.left p h.right
      (fun _ t => short_arity _ _ _ _ t)) b

/-- Includes generation of the two-sided capacity records and the
common-word product from the pivot recursion and report graph. -/
theorem raw_tapes : Tapes size raw := by
  apply uniform
  intro ι F
  have b := Bound.base (fun i => (F i).size)
  have hc : Short (fun i => (F i).size) (fun i => (F i).raw) :=
    b.mono (fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact raw_pt (F := F) (PT.id hc)
    (b.mono (fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    (b.mono (fun _ => Nat.le_add_left _ _))

/-- The factor contributed by the two-sided capacity state, separated
from the pivot recursion and the report graph. -/
def time (v : Task) (k : ℕ) :=
  (v.raw.length + v.limit + 3)^k *
    2 ^ (k * (200 * digits v.C.P.C * (1 + v.C.P.T/v.C.P.C)))

theorem time_le (v : Task) (k : ℕ) : (v.size+2)^k ≤ v.time k := by
  let c := 200 * digits v.C.P.C * (1 + v.C.P.T/v.C.P.C)
  have he : 2^bits v.C.P ≤ 2^c := Nat.pow_le_pow_right (by decide) (bits_le v.C.P)
  have hm := Nat.le_mul_of_pos_right (v.raw.length+v.limit+2) (Nat.two_pow_pos c)
  have h : v.size + 2 ≤ (v.raw.length + v.limit + 3) * 2^c := by
    rw [show v.raw.length+v.limit+3 = v.raw.length+v.limit+2+1 from rfl,
      Nat.add_mul,Nat.one_mul]
    unfold size
    omega
  apply (Nat.pow_le_pow_left h k).trans
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm c k]
  exact le_rfl

theorem at_rate :
    ∃ (p : Prog) (k : ℕ), ∀ v : Task,
      let tm := compile p.machine
      let init := setup (p.start, streams v.raw [])
      (∀ η, v.Hyp η → v.guarantee η) ∧
      ∃ j ≤ v.time k, ∃ q, tm.Halts j init (setup (q,streams v.output [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a init = some b →
          space b.2 ≤ v.raw.length + 4*v.time k + 4 := by
  obtain ⟨p,k,h⟩ := raw_tapes
  refine ⟨p,k,fun v => ?_⟩
  obtain ⟨hg,j,hj,q,hq,hs⟩ := h v
  have ht := v.time_le k
  refine ⟨hg,j,hj.trans ht,q,hq,fun a ha b hb => ?_⟩
  exact (hs a ha b hb).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _) _)

end
end IntervalSums.ServiceDP.Task
