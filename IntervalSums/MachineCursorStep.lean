/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalRoom
public import IntervalSums.MachineSinglePivot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # One descent finds both the pivot rank and the ancestors -/
namespace IntervalSums.Machine.Physical.Cursor
open Comparison.Pivot.Band Anchor.Search Words.Dimensions Words.Threshold
set_option maxHeartbeats 600000
set_option maxRecDepth 4096


structure Pos where
  height : ℕ
  offset : ℕ
  base : ℕ
  found : Bool

def start (a : ℕ) : Pos := ⟨a,0,0,false⟩

def step (i j : ℕ) (u : Pos) : Pos :=
  let d := u.height - 1
  let v := (perfect d).size
  let f := u.found || decide (j = u.offset)
  if u.height = 0 then u
  else if u.offset < i then
    if i < u.offset+1+v then ⟨d,u.offset+1,u.base,f⟩
    else ⟨d,u.offset+1+v,u.base+(v+1),f⟩
  else ⟨0,u.offset,u.base+v,u.found⟩

def rank (i : ℕ) (u : Pos) := u.base + (perfect u.height).orderAt u.offset i
def hit (i j : ℕ) (u : Pos) := u.found = true ∨ (perfect u.height).ancestor u.offset i j

theorem step_rank (i j : ℕ) (u : Pos) : rank i (step i j u) = rank i u := by
  rcases u with ⟨_|h,o,r,f⟩
  · rfl
  · simp only [step,Nat.succ_sub_one,Nat.succ_ne_zero,if_false,rank]
    split_ifs <;> simp [perfect,Requests.orderAt, *]
    omega

theorem step_hit (i j : ℕ) (u : Pos) : hit i j (step i j u) ↔ hit i j u := by
  rcases u with ⟨_|h,o,r,f⟩
  · rfl
  · simp only [step,Nat.succ_sub_one,Nat.succ_ne_zero,if_false,hit]
    split_ifs <;> simp [perfect,Requests.ancestor, *,or_assoc]

theorem step_bound (i j : ℕ) (u : Pos) :
    (step i j u).height ≤ u.height-1 ∧
    max (step i j u).offset (step i j u).base + (perfect (step i j u).height).size ≤
      max u.offset u.base + (perfect u.height).size := by
  rcases u with ⟨_|h,o,r,f⟩
  · simp [step]
  · simp only [step,Nat.succ_sub_one,Nat.succ_ne_zero,if_false]
    split_ifs <;> simp only [perfect,Requests.size] <;> omega

def scan (a i j : ℕ) : ℕ → Pos
  | 0 => start a
  | k+1 => step i j (scan a i j k)

theorem scan_spec (a i j k : ℕ) :
    let u := scan a i j k
    u.height ≤ a-k ∧ max u.offset u.base + (perfect u.height).size ≤ (perfect a).size ∧
    rank i u = (perfect a).orderAt 0 i ∧ (hit i j u ↔ (perfect a).ancestor 0 i j) := by
  induction k with
  | zero => simp [scan,start,rank,hit]
  | succ k ih =>
    obtain ⟨hh,hb,hr,ht⟩ := ih
    obtain ⟨hu,hv⟩ := step_bound i j (scan a i j k)
    rw [scan]
    exact ⟨by omega,hv.trans hb,(step_rank ..).trans hr,(step_hit ..).trans ht⟩

theorem result (a i j : ℕ) :
    (scan a i j a).base = (perfect a).orderAt 0 i ∧
    ((scan a i j a).found = true ↔ (perfect a).ancestor 0 i j) := by
  obtain ⟨hh,_,hr,ht⟩ := scan_spec a i j a
  have he : (scan a i j a).height = 0 := by omega
  simpa [rank,hit,he,perfect,Requests.orderAt,Requests.ancestor] using And.intro hr ht

end IntervalSums.Machine.Physical.Cursor
