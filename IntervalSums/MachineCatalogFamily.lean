/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCatalogRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Constructing all strands and all contents on tape -/
namespace IntervalSums.Machine.Catalog
open Packets Enumeration
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {ι : Type} {R m k : ι → ℕ} {x : ι → Tape}

theorem leftLength {A B : ι → Type} {a : (i : ι) → Enumeration (A i)}
    {b : (i : ι) → Enumeration (B i)}
    (hb : Bound R (fun i => ((a i).prod (b i)).entries.length))
    (hp : ∀ i, 0 < (b i).entries.length) :
    Bound R (fun i => (a i).entries.length) := by
  apply hb.mono
  intro i
  simp only [Enumeration.prod,List.length_product]
  exact Nat.le_mul_of_pos_right _ (hp i)

theorem rightLength {A B : ι → Type} {a : (i : ι) → Enumeration (A i)}
    {b : (i : ι) → Enumeration (B i)}
    (hb : Bound R (fun i => ((a i).prod (b i)).entries.length))
    (hp : ∀ i, 0 < (a i).entries.length) :
    Bound R (fun i => (b i).entries.length) := by
  apply hb.mono
  intro i
  simp only [Enumeration.prod,List.length_product]
  exact Nat.le_mul_of_pos_left _ (hp i)

theorem strand_pt (hm : PT R x (fun u => ticks (m u))) (hk : PT R x (fun u => ticks (k u)))
    (hle : ∀ u, k u ≤ Full.cap (m u)) (h2 : Bound R (fun u => 2^m u))
    (hb : Bound R (fun u => (Enumerate.strand (m u) (k u)).entries.length)) :
    PT R x (fun u => table strand (Enumerate.strand (m u) (k u)).entries) := by
  let d := fun u => m u - k u / 2 + 1
  let a := fun u (_ : Fin (k u)) => Enumerate.row (m u) (k u) 0
  let b := fun u (j : Fin (d u)) => Enumerate.row (m u) (k u) j
  have ha (u) : 0 < (pi (a u)).entries.length :=
    (Bounded.pi (fun _ => Enumerate.row_bound (hle u) 0)).pos
  have hc (u) : 0 < (pi (b u)).entries.length :=
    (Bounded.pi (fun j => Enumerate.row_bound (hle u) j)).pos
  have hv : Bound R (fun u => ((pi (a u)).prod (pi (b u))).entries.length) := hb
  have hl := tabPi a (fun _ _ => sorted) hk ha (leftLength hv hc) (by
    intro z hz
    exact row_pt (down hm z) (down hk z) (i := fun _ => 0) (PT.const z.input [])
      (h2.pull (fun j : Axis k => j.1)) hz)
  have hr := tabPi b (fun _ _ => sorted) (depth_pt hm hk) hc (rightLength hv ha) (by
    intro z hz
    exact row_pt (down hm z) (down hk z) (i := fun j => (atAxis d j).val) z.left
      (h2.pull (fun j : Axis d => j.1)) hz)
  exact hl.depProduct hr

theorem family_pt (hm : PT R x (fun u => ticks (m u))) (h2 : Bound R (fun u => 2^m u))
    (hb : Bound R (fun u => (Enumerate.family (m u)).entries.length)) :
    PT R x (fun u => table family (Enumerate.family (m u)).entries) := by
  let l := fun u => Full.cap (m u)
  apply tabPi (fun u (j : Fin (l u)) => Enumerate.strand (m u) j.val) (fun _ _ => strand)
    (cap_pt hm) (fun u => (Enumerate.family_bound (m u)).pos) hb
  intro z hz
  exact strand_pt (down hm z) (k := fun j => (atAxis l j).val) z.left
    (fun j => (atAxis l j).isLt.le) (h2.pull (fun j : Axis l => j.1)) hz

theorem repeat_pt {A : ι → Type} (v : (i : ι) → Enumeration (A i))
    (e : (i : ι) → A i → Tape)
    (h : PT R x (fun i => table (e i) (v i).entries))
    (hn : PT R x (fun u => ticks (k u)))
    (hp : ∀ i, 0 < (pi (fun _ : Fin (k i) => v i)).entries.length)
    (hb : Bound R (fun i => (pi (fun _ : Fin (k i) => v i)).entries.length)) :
    PT R x (fun i => table (vec (fun _ => e i)) (pi (fun _ : Fin (k i) => v i)).entries) :=
  tabPi (fun i _ => v i) (fun i _ => e i) hn hp hb (fun z _ => down h z)

theorem power_pt {A : ι → Type} (v : (i : ι) → Enumeration (A i))
    (e : (i : ι) → A i → Tape)
    (hn : PT R x (fun u => ticks (k u))) (hk : ∀ i, 0 < k i)
    (hp : ∀ i, 0 < (pi (fun _ : Fin (k i) => v i)).entries.length)
    (hb : Bound R (fun i => (pi (fun _ : Fin (k i) => v i)).entries.length))
    (body : Bound R (fun i => (v i).entries.length) →
      PT R x (fun i => table (e i) (v i).entries)) :
    PT R x (fun i => table (vec (fun _ => e i)) (pi (fun _ : Fin (k i) => v i)).entries) :=
  repeat_pt v e (body (hb.mono (fun i => factor_le
    (fun _ : Fin (k i) => v i) (hp i) ⟨0,hk i⟩))) hn hp hb

theorem contents_pt (hm : PT R x (fun u => ticks (m u))) (h2 : Bound R (fun u => 2^m u))
    (hb : Bound R (fun u => (Enumerate.contents (m u)).entries.length)) :
    PT R x (fun u => table contents (Enumerate.contents (m u)).entries) := by
  let a := fun u (_ : Fin 3) => Enumerate.family (m u)
  have ha (u) : 0 < (pi (a u)).entries.length :=
    (Bounded.pi (fun _ => Enumerate.family_bound (m u))).pos
  have hh : Bound R (fun u => (pi (fun _ : Fin 96 => pi (a u))).entries.length) := hb
  have hz := power_pt (fun u => pi (a u)) (fun _ => vec (fun _ => family))
    (k := fun _ => 96) (PT.const hm.input _) (fun _ => Nat.succ_pos _)
    (fun u => (Enumerate.contents_bound (m u)).pos) hh (fun h =>
      power_pt (fun u => Enumerate.family (m u)) (fun _ => family) (k := fun _ => 3)
        (PT.const hm.input _) (fun _ => Nat.succ_pos _) ha h (family_pt hm h2))
  exact hz

end IntervalSums.Machine.Catalog
