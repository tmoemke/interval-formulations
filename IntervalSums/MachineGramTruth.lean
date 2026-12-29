/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramReply
public import IntervalSums.MachineOrdCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Evaluating requests on rational endpoint positions -/
namespace IntervalSums.Machine.Probes
open Catalog Comparison Upper.Uniform
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def address {T : ℕ} : Probe T → Machine.Tape
  | .inl (i,j,k) => Frame.encode (fin i) (Frame.encode (fin j) (ticks k))
  | .inr k => ticks k

theorem encoded {T : ℕ} (a : Probe T) :
    probe a = Frame.encode [a.isLeft] (address a) := by
  rcases a with ⟨_,_,_⟩|_ <;> rfl

variable {ι : Type} {R d U : ι → ℕ} {x : ι → Machine.Tape}
    {hp : ∀ i, 0 < U i} {s : (i : ι) → Seed (U i) (hp i)}
    {y : (i : ι) → Number (d i)}
    {w : (i : ι) → Probe (steps (U i))}

theorem key_pt {u : (i : ι) → Fin (steps (U i))}
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hu : PT R x (fun i => ticks (u i).val)) :
    PT R x (fun i => Frame.encode (ticks (s i (u i)).1.val) (ticks (s i (u i)).2.val)) := by
  have g : PT R x (fun i => table (fun j => (GramLP.keys (U i) (hp i)).code (s i j))
      (List.finRange (steps (U i)))) := hs
  apply (g.finIndex hu).eq
  intro i
  simp only [GramLP.keys,Listing.prod,pairKey,GramLP.residue_code]

theorem truth_pt (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hw : PT R x (fun i => probe (w i))) :
    PT R x (fun i => ticks (truthful (s i) (y i) (w i)).val) := by
  have v := hw.eq (fun i => encoded (w i))
  apply v.left.split
  · let ix := fun j : {i // (w i).isLeft = false} => j.val
    have e (j : {i // (w i).isLeft = false}) : ∃ k, w (ix j) = .inr k := by
      have := j.property
      unfold ix
      cases h : w j.val with
      | inl a => simp [h] at this
      | inr k => exact ⟨k,rfl⟩
    choose k hk using e
    have g := (v.right.pull ix).eq (z := fun j => ticks (k j)) (fun j => by rw [hk]; rfl)
    have f := bit_pt (y := fun j => y (ix j)) (hd.pull ix) (hy.pull ix) g
    apply (f.ite (PT.const f.input (ticks 1)) (PT.const f.input [])).eq
    intro j
    rw [hk,truthful]
    split <;> rfl
  · let ix := fun j : {i // (w i).isLeft = true} => j.val
    have e (j : {i // (w i).isLeft = true}) : ∃ a, w (ix j) = .inl a := by
      have := j.property
      unfold ix
      cases h : w j.val with
      | inl a => exact ⟨a,rfl⟩
      | inr k => simp [h] at this
    choose a ha using e
    have g := (v.right.pull ix).eq (z := fun j => Frame.encode (fin (a j).1)
      (Frame.encode (fin (a j).2.1) (ticks (a j).2.2))) (fun j => by rw [ha]; rfl)
    have f := key_pt (u := fun j => (a j).1) (hs.pull ix) g.left
    have q := (GramLP.prime_pt hp hU).countNat.pull ix
    apply (reply_pt (fun j => (prime_spec (hp (ix j))).1.pos) q
      (y := fun j => y (ix j)) (a := fun j => s (ix j) (a j).1)
      (hd.pull ix) (hy.pull ix) g.right.right f.left.countNat f.right.countNat).eq
    intro j
    rw [ha]
    rfl

theorem agrees_pt {b : (i : ι) → Option (Probe (steps (U i)) × Reply)}
    (hU : PT R x (fun i => ticks (U i)))
    (hs : PT R x (fun i => (GramLP.seeds (U i) (hp i)).code (s i)))
    (hd : PT R x (fun i => ticks (d i))) (hy : PT R x (fun i => field (y i).val))
    (hb : PT R x (fun i => opt (pairKey probe fin) (b i))) :
    TestsPT R x (fun i => Script.agrees (truthful (s i) (y i)) (b i) = true) := by
  apply hb.byOption
  · intro κ ix he
    exact (PT.const (hb.pull ix).input [true]).eq (by intro j; simp [he,Script.agrees])
  · intro κ ix u he hu
    have q := truth_pt (s := fun v => s (ix v)) (w := fun v => (u v).1)
      (hU.pull ix) (hs.pull ix) (hd.pull ix) (hy.pull ix) hu.left
    apply (q.countNat.decNatEq hu.right.countNat).truth.eq
    intro j
    simp [he,Script.agrees,Fin.ext_iff]

end IntervalSums.Machine.Probes
