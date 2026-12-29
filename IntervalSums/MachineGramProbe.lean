/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramTrace

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The exposed data of a request and its answers -/
namespace IntervalSums.Machine.Probes
open Catalog Comparison Upper.Uniform
set_option maxHeartbeats 600000
variable {T U r : ℕ}

def probe : Probe T → Machine.Tape
  | .inl (i,j,k) => Frame.encode [true] (Frame.encode (fin i) (Frame.encode (fin j) (ticks k)))
  | .inr k => Frame.encode [false] (ticks k)

def vector {A : Type} (e : A → Machine.Tape) (f : Slot T → A) :=
  Frame.encode (vec (fun _ => vec (fun _ => e)) (fun i j => f (.inl (i,j)))) (e (f (.inr ())))

def query (w : Slot T → Option (Probe T × Reply)) :=
  vector (opt (pairKey probe fin)) w

def request (e : Upper.Uniform.Request U) := query e.val

def script (s : Script U r) := vec (fun _ => request) s

theorem probe_inj : Function.Injective (probe (T := T)) := by
  rintro (⟨i,j,k⟩|k) (⟨u,v,w⟩|w) h <;> simp only [probe] at h <;> obtain ⟨hb,h⟩ := Words.Lists.Input.frame_inj h <;>
    try simp at hb
  · obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj h
    obtain ⟨hm,hk⟩ := Words.Lists.Input.frame_inj hr
    rw [fin_inj hl,fin_inj hm,show k = w by simpa [ticks] using congrArg List.length hk]
  · rw [show k = w by simpa [ticks] using congrArg List.length h]

theorem vector_inj {A : Type} {e : A → Machine.Tape} (he : Function.Injective e) :
    Function.Injective (vector (T := T) e) := by
  intro f g h
  obtain ⟨hl,hr⟩ := Words.Lists.Input.frame_inj h
  have hh := vec_inj (fun _ => vec_inj (fun _ => he)) hl
  funext b
  rcases b with ⟨i,j⟩|⟨⟩
  · exact congrFun (congrFun hh i) j
  · exact he hr

theorem query_inj : Function.Injective (query (T := T)) :=
  vector_inj (opt_inj (pair_inj probe_inj fin_inj))

theorem request_inj : Function.Injective (request (U := U)) :=
  fun _ _ h => Subtype.ext (query_inj h)

theorem script_inj : Function.Injective (script (U := U) (r := r)) :=
  vec_inj (fun _ => request_inj)

end IntervalSums.Machine.Probes
