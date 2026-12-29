/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicTime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A uniform tape program for the signed counter tables

One tape holds the accuracy, the cut map, an address table of signed
coefficients and one scale table per coordinate. The output contains
the resolution, the scales with their levels and the counter lists at
all cuts. Arc rewards and score programs are not used in this stage.
-/

namespace IntervalSums.Machine.Dyadic
open CutGraph CutConstruct Words.Mass CutDyadic CutSize SumProgram Multitape

section Encoding
variable {G C I D : Type} [Fintype I] [Fintype C] [Fintype D] [DecidableEq I]
    {n : Nat} (W : Problem G C I D n) (key : I → Tape)
    (cs : List C) (qs : List I) (ds : List D) (g : Nat → Nat) (ε : Rat)

def argument :=
  Frame.encode (ratField ε) (Frame.encode (slotTable n g)
    (Frame.encode (table (address key W.query W.cut W.w) ds)
      (coords (raw key W.a W.b W.scale) cs qs)))

def result :=
  let Z := W.prepare (g n) ε
  Frame.encode (ticks Z.resolution)
    (Frame.encode (coords (prepared key Z.a Z.b Z.scale Z.lev) cs qs)
      (Words.Generate.output qs cs (List.range (n+1)) (tables W g ε)))

end Encoding

theorem build {ι : Type} {R n : ι → Nat}
    {I D G C : ι → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (C i)]
    {ds : (i : ι) → List (D i)} {qs : (i : ι) → List (I i)} {cs : (i : ι) → List (C i)}
    {key : (i : ι) → I i → Tape}
    {g : ι → Nat → Nat} {ε : ι → Rat}
    {W : (i : ι) → Problem (G i) (C i) (I i) (D i) (n i)}
    (hd : ∀ i, Order (ds i)) (hc : ∀ i, Order (cs i))
    (hq : ∀ i, Order (qs i)) (hk : ∀ i, Function.Injective (key i))
    (ha : ∀ i v, (W i).a v ≤ n i) (hb : ∀ i v, (W i).b v ≤ n i)
    (hx : Short R (fun i => argument (W i) (key i) (cs i) (qs i) (ds i) (g i) (ε i)))
    (hw : Bound R (fun i => 2^(CutSize.signedWidth (Fintype.card (I i)) (Fintype.card (C i))
      (g i (n i)) (ε i)))) :
    PT R (fun i => argument (W i) (key i) (cs i) (qs i) (ds i) (g i) (ε i))
      (fun i => result (W i) (key i) (cs i) (qs i) (g i) (ε i)) := by
  unfold argument at hx
  have z := PT.id hx
  have he := z.left
  have hs := z.right.left
  have hd' := z.right.right.left
  have hq' := z.right.right.right
  have hu := lastSlot hs
  have p := prepareAll (W := W) (ε := ε) hu hq'
  have t := generate (W := W) hd hc hq hk ha hb hd' hs hq' he hw
  exact he.cutResolution.pair (p.pair t)


structure Source where
  n : Nat
  arcs : Nat
  d : Nat
  m : Nat
  addresses : Nat
  W : Problem (Fin arcs) (Fin d) (Fin m) (Fin addresses) n
  g : Nat → Nat
  ε : Rat
  positive : 0 < ε
  small : ε ≤ 1
  dimension : 1 ≤ d
  left : ∀ v, W.a v ≤ n
  right : ∀ v, W.b v ≤ n

namespace Source

def name {n : Nat} (i : Fin n) := field i.val

theorem injective (n : Nat) : Function.Injective (name (n := n)) :=
  fun _ _ h => Fin.ext (Codec.nat.injective h)

theorem order (n : Nat) : Order (List.finRange n) :=
  ⟨List.nodup_finRange _,List.mem_finRange⟩

def tape (i : Source) :=
  argument i.W name (List.finRange i.d) (List.finRange i.m)
    (List.finRange i.addresses) i.g i.ε

def output (i : Source) :=
  result i.W name (List.finRange i.d) (List.finRange i.m) i.g i.ε

def size (i : Source) := i.tape.length + i.g i.n + i.m + i.d + 2
def budget (i : Source) := resource i.size (i.g i.n) i.m i.d i.ε

theorem pt : PT budget tape output := by
  have hx : Short budget tape := (Bound.base budget).mono (by
    intro i
    apply Nat.le_trans _ (Nat.le_add_right i.size _)
    unfold size
    omega)
  apply build (W := fun i : Source => i.W) (fun i => order i.addresses)
    (fun i => order i.d) (fun i => order i.m) (fun i => injective i.m)
    (fun i => i.left) (fun i => i.right) hx
  refine (Bound.base budget).mono (fun i => ?_)
  rw [Fintype.card_fin,Fintype.card_fin]
  exact Nat.le_add_left _ _


/-- Full tape time for computing signed counter tables. The degree is
uniform over the number of coordinates, the accuracy and all data. -/
theorem tapes :
    ∃ (p : Prog) (k : Nat), ∀ i : Source,
      let tm := compile p.machine
      let src := setup (p.start, streams i.tape [])
      let T := (i.size:ℝ) ^ (k * rate i.d i.ε)
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams i.output [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ i.tape.length + 4*T + 4 := by
  exact signedTapes (N := size) (u := fun i => i.g i.n) (m := Source.m) (d := Source.d)
    (by intro i; simp only [size]; omega) (by intro i; simp only [size]; omega)
    (by intro i; simp only [size]; omega) Source.dimension Source.positive Source.small pt

end Source
end IntervalSums.Machine.Dyadic
