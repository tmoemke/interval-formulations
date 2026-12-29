/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapPoly
public import IntervalSums.AdaptiveBatchPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Corollary 14 on four tapes

The only external data are the original rules and lists, their rational
outputs, the prescribed parameters and capacities. Rank, discovery
rounds, and the bound on the number of copies need no certificates. -/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord Machine Multitape SumProgram
noncomputable section

/-- Use the maximum of the prescribed capacities, with indices 1 through n. -/
def Config.standard (n C : ℕ) (u : ℕ → ℕ) (hc : 0 < C) : Config n where
  C := C
  h := Nat.clog 2 n
  T := (Finset.Icc 1 n).sup u
  u := u
  hc := hc
  fit := Nat.le_pow_clog (by decide) _
  bound z hz hn := Finset.le_sup (f := u) (Finset.mem_Icc.mpr ⟨hz,hn⟩)

/-- The score routine never inserts a new batch interval. -/
theorem moves : Moves where
  score := by
    intro ι q n x P c K w h hc hk hw
    have start := View.open_pt hw.afterNat.left h.right.right hk hc.right.right.left
    have add := hw.firstNat.addNat hc.right.right.right.right
    apply (hc.left.ite start.firstNat add).eq
    intro i
    cases c i <;> rfl
  move := by
    intro ι q n x P c K w h hc hk hw
    have start := View.open_pt hw.afterNat.left h.right.right hk hc.right.right.left
    have add := Batch.send_pt (w := w) hw h.right.right h.left h.right.left
      hc.right.right.left hc.right.right.right.left hc.right.right.right.right
    apply (hc.left.ite start (hc.right.left.ite hw add)).eq
    intro i
    cases c i <;> rfl

namespace Book
open scoped Classical
variable {S R A : Type} {n : ℕ} {G : Grammar S R A} {L : Layout G n}
    {P : Config n} (B : Book L P)

def resource := B.input.length + 2 ^ bits P

def time (k : ℕ) := (B.input.length + 3)^k *
  2 ^ (k * (200 * digits P.C * (1 + P.T/P.C)))

theorem time_le (k : ℕ) : (B.resource + 2)^k ≤ B.time k := by
  let c := 200 * digits P.C * (1 + P.T/P.C)
  have he : 2^bits P ≤ 2^c := Nat.pow_le_pow_right (by decide) (bits_le P)
  have hh : B.input.length + 2 ≤ (B.input.length + 2) * 2^c :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have h : B.resource + 2 ≤ (B.input.length + 3) * 2^c := by
    rw [show B.input.length + 3 = B.input.length + 2 + 1 from rfl, Nat.add_mul,Nat.one_mul]
    unfold resource
    omega
  apply (Nat.pow_le_pow_left h k).trans
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm c k]
  exact le_rfl

/-- A rational output is a table in coordinate order. The printer
copies its entries without any common-denominator expansion. -/
def rational {d : ℕ} (g : Fin d → R → ℚ) : Book L P :=
  {B with value := fun t => table (fun i => ratField (g i t)) (List.finRange d)}

variable {ι : Type} {N : ι → ℕ} {U T Z : ι → Type}
    {H : (i : ι) → Grammar (U i) (T i) (Z i)}
    {J : (i : ι) → Layout (H i) (N i)} {Q : (i : ι) → Config (N i)}

theorem expanded_pt {q : ι → ℕ} {x : ι → Tape} {b : (i : ι) → Book (J i) (Q i)}
    (h : PT q x (fun i => (b i).input)) (p : Bound q (fun i => 2 ^ bits (Q i))) :
    PT q x (fun i => (b i).output) :=
  output_pt moves h p

/-- One finite control and exponent for an arbitrary indexed family.
The running time is exponential only in the size of the record, and
polynomial in the length of the original request tape. -/
theorem tapes (b : (i : ι) → Book (J i) (Q i)) :
    ∃ (p : Prog) (k : ℕ), ∀ i,
      let a := b i
      let tm := compile p.machine
      let src := setup (p.start, streams a.input [])
      ∃ j ≤ a.time k, ∃ q, tm.Halts j src (setup (q,streams a.output [])) ∧
        ∀ s ≤ j, ∀ u, tm.run s src = some u →
          space u.2 ≤ a.input.length + 4*(a.time k) + 4 := by
  have r := Bound.base (fun i => (b i).resource)
  have a : Short (fun i => (b i).resource) (fun i => (b i).input) :=
    r.mono (fun _ => Nat.le_add_right ..)
  have p := expanded_pt (b := b) (PT.id a) (r.mono (fun _ => Nat.le_add_left ..))
  obtain ⟨m,k,h⟩ := p.tapes
  refine ⟨m,k,fun i => ?_⟩
  obtain ⟨j,hj,q,hq,hs⟩ := h i
  have ht := (b i).time_le k
  refine ⟨j,hj.trans ht,q,hq,fun s le u e => ?_⟩
  exact (hs s le u e).trans (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _) _)

end Book
end
end IntervalSums.Adaptive.Cap
