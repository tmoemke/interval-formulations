/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeOffer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Updating the table and the best accepted root on tape
-/
namespace IntervalSums.Machine.TreeDP
open Flow
namespace Data
variable {S T : Type} (d : Data S T)

def put (f : S → System.Entry T Rat) (s : S) (v : System.Entry T Rat) :=
  letI := d.eq
  Function.update f s v

def store (a : System.Table S T Rat) :=
  Frame.encode (d.rows a.lookup) (encode (view d.message a.answer))

def insert (t : T) (a : System.Table S T Rat) :=
  letI := d.eq
  letI := d.root
  d.G.insert d.price t a

def scan (ts : List T) :=
  letI := d.eq
  letI := d.root
  d.G.scan d.price ts

theorem update (t : T) (a : System.Table S T Rat) :
    (d.insert t a).lookup =
      d.put a.lookup (d.G.src t)
        (System.better (d.G.offer d.price a.lookup t) (a.lookup (d.G.src t))) := rfl

theorem answer (t : T) (a : System.Table S T Rat) :
    (d.insert t a).answer = if d.accepts t then
      System.better (d.G.offer d.price a.lookup t) a.answer else a.answer := by
  letI := d.root
  simp only [insert,System.insert,accepts,decide_eq_true_eq]

end Data

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {U V : ι → Type}
    {d : (i : ι) → Data (U i) (V i)} {t : (i : ι) → V i}
    {s : (i : ι) → U i} {f : (i : ι) → U i → System.Entry (V i) Rat}
    {v : (i : ι) → System.Entry (V i) Rat} {a : (i : ι) → System.Table (U i) (V i) Rat}

theorem put_pt (h : PT R x (fun i => (d i).rows (f i)))
    (hs : PT R x (fun i => (d i).key (s i)))
    (hv : PT R x (fun i => encode (view (d i).message (v i)))) :
    PT R x (fun i => (d i).rows ((d i).put (f i) (s i) (v i))) := by
  let first := fun j : StepIndex (fun i => (d i).states.data) => j.1
  unfold Data.rows assoc at h ⊢
  have z := h.localInput
  have test := z.left.left.same (z.right.comp (hs.pull first))
  have g := test.ite (z.right.comp (hv.pull first)) z.left.right
  apply h.tabulate
  apply (z.left.left.pair g).eq
  intro j
  letI := (d j.1).eq
  simp only [first,Data.put,Function.update_apply,beq_iff_eq,(d j.1).inj.eq_iff]
  split <;> rfl

theorem insert_pt (h : PT R x (fun i => (d i).rule (t i)))
    (g : PT R x (fun i => (d i).store (a i))) :
    PT R x (fun i => (d i).store ((d i).insert (t i) (a i))) := by
  let offer := fun i => (d i).G.offer (d i).price (a i).lookup (t i)
  have he := offer_pt h g.left
  have hc := lookup_pt g.left h.right.left
  have hu := (best_pt he hc).eq (z := fun i =>
    encode (view (d i).message (System.better (offer i) ((a i).lookup ((d i).G.src (t i))))))
    (fun i => by rw [view_better])
  have hl := put_pt g.left h.right.left hu
  have hr := h.right.right.left.ite (best_pt he g.right) g.right
  apply (hl.pair hr).eq
  intro i
  rw [Data.store,Data.update,Data.answer]
  split <;> simp only [view_better,offer]

end IntervalSums.Machine.TreeDP
