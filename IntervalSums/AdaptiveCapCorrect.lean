/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapGrammar

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Capacity tests are sound and keep all derivations with slack

The forest invariant records where descendants cannot add load.
This permits arbitrary orders of siblings and arbitrary letters between
them, without any restriction on how many times a state may be visited.
-/
namespace IntervalSums.Adaptive.Cap.Layout
open CutCommonWord
variable {S R A : Type} {n : ℕ} {G : Grammar S R A} (L : Layout G n) (P : Config n)

private def SafeAt (u f a o : ℕ) := (o = 0 → a = 0) ∧ (o = 1 → f + a ≤ u)

private theorem merge {u f a b i j : ℕ}
    (l : SafeAt u f a i) (r : SafeAt u f b j) :
    SafeAt u f (a + b) (i + j) := by
  unfold SafeAt at *
  omega

private theorem close_rule {f : ℕ → ℕ} {t : L.Rule P} {z a : ℕ}
    (r : L.At P f (G.src (L.erase P t)) t.val.2)
    (h : SafeAt (P.u z) (f z + (L.op (L.erase P t)).weight z) a
      (owned L.slot (G.parts (L.erase P t)) z)) :
    SafeAt (P.u z) (f z) ((L.op (L.erase P t)).weight z + a)
      (atK (L.slot (G.src (L.erase P t))) z) := by
  have cov := L.cover (L.erase P t) z
  constructor
  · intro hn
    rw [(L.form _).zero hn,h.1 (by omega)]
  · intro ho
    by_cases q : (L.op (L.erase P t)).done z = 0
    · have := h.2 (by omega)
      omega
    · rw [h.1 (by omega),Nat.add_zero,Cmd.done_pos (Nat.pos_of_ne_zero q)]
      exact (Cmd.bounds (L.form _) t.val.2.property r).1.trans t.property.1

private theorem sound_forest {ps ts ws} (h : Derives (L.expand P) ps ts ws)
    (f : ℕ → ℕ) (r : ∀ s, .inl s ∈ ps → L.At P f s.1 s.2) (z : ℕ) :
    SafeAt (P.u z) (f z) (L.load (ts.map (L.erase P)) z)
      (owned (fun s => L.slot s.1) ps z) := by
  induction h generalizing f with
  | nil => simp [SafeAt,owned,load]
  | letter a _ ih => exact ih f (fun s h => r s (List.mem_cons_of_mem _ h))
  | child t _ _ ih ih' =>
    have root := r _ (List.mem_cons_self ..)
    have head := ih (fun z => f z + (L.op (L.erase P t)).weight z) (by
      intro s hs
      obtain ⟨mem,e⟩ := mem_decorate hs
      rw [e]
      exact L.child_at P (t := t) root mem)
    have tail := ih' f (fun s h => r s (List.mem_cons_of_mem _ h))
    simp only [expand,owned_decorate] at head
    simp only [List.map_cons,List.map_append,load_cons,load_append,owned,← Nat.add_assoc]
    exact merge (L.close_rule P (t := t) root head) tail

/-- Every derivation of the expanded grammar projects to an exact
capacity-feasible derivation with the same word. -/
theorem sound {ts ws} (h : Accepted (L.expand P) ts ws) :
    Accepted G (ts.map (L.erase P)) ws ∧ L.Safe P 0 (ts.map (L.erase P)) := by
  obtain ⟨⟨s,u⟩,⟨root,e⟩,d⟩ := h
  change u = empty P at e
  subst u
  refine ⟨⟨s,root,L.project P d⟩,?_⟩
  intro z hz hn
  have h := L.sound_forest P d (fun _ => 0) (by
    simp only [List.mem_singleton,Sum.inl.injEq]
    rintro _ rfl
    exact L.root_at P root) z
  have hmem : (Cell.mk 1 n).Has z := ⟨hz,hn⟩
  have := h.2 (by simp [owned,atK,(L.root s root).1,hmem])
  simpa using this

private theorem keep_forest {ps ts ws} (h : Derives G ps ts ws) (σ : S → Store P)
    (f : ℕ → ℕ) (r : ∀ s, .inl s ∈ ps → L.At P f s (σ s))
    (ok : ∀ z, 1 ≤ z → z ≤ n → f z + L.load ts z + P.C*P.h ≤ P.u z) :
    ∃ vs, Derives (L.expand P) (ps.map (decorate σ)) vs ws ∧ vs.map (L.erase P) = ts := by
  induction h generalizing f σ with
  | nil => exact ⟨[],.nil,rfl⟩
  | letter a _ ih =>
    obtain ⟨vs,d,e⟩ := ih σ f (fun s h => r s (List.mem_cons_of_mem _ h)) ok
    exact ⟨vs,.letter a d,e⟩
  | @child t ps ts us w x _ _ ih ih' =>
    have a := r (G.src t) (List.mem_cons_self ..)
    have spec := Cmd.bounds (L.form t) (σ (G.src t)).property a
    have allowed : L.Allowed P (t,σ (G.src t)) := by
      apply L.allowed_of_test P a
      have m := L.pivot_in t
      have b := ok _ m.1 m.2
      rw [load_cons,load_append] at b
      exact spec.2.trans (by omega)
    let v : L.Rule P := ⟨(t,σ (G.src t)),allowed⟩
    obtain ⟨hs,dh,eh⟩ := ih (L.next P v) (fun z => f z + (L.op t).weight z)
      (fun _ h => L.child_at P (t := v) a h) (by
        intro z h1 h2
        have := ok z h1 h2
        rw [load_cons,load_append] at this
        omega)
    obtain ⟨rs,dr,er⟩ := ih' σ f (fun s h => r s (List.mem_cons_of_mem _ h)) (by
      intro z h1 h2
      have := ok z h1 h2
      rw [load_cons,load_append] at this
      omega)
    exact ⟨_,.child v dh dr,by rw [List.map_cons,List.map_append,eh,er]; rfl⟩

/-- Slack is measured without truncated subtraction. In particular a
strictly negative inner capacity permits no derivation. -/
theorem complete {ts ws} (h : Accepted G ts ws) (safe : L.Safe P (P.C*P.h) ts) :
    ∃ vs, Accepted (L.expand P) vs ws ∧ vs.map (L.erase P) = ts := by
  obtain ⟨s,root,d⟩ := h
  obtain ⟨vs,e,pr⟩ := L.keep_forest P d (fun _ => empty P) (fun _ => 0) (by
    simp only [List.mem_singleton,Sum.inl.injEq]
    rintro _ rfl
    exact L.root_at P root) (by simpa [Safe] using safe)
  exact ⟨vs,⟨(s,empty P),⟨root,rfl⟩,e⟩,pr⟩

end IntervalSums.Adaptive.Cap.Layout
