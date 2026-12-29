/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Model
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An ordered recursion and a graph spelling the same word

A rule has an ordered list of parts. Repeated child states denote separate
occurrences. A derivation records rules in preorder, and letters in the
order in which they are read. In the product the letters are arcs, so that
parallel arcs are kept distinct. The graph need not be deterministic.
-/

namespace IntervalSums.CutCommonWord
open Finset
variable {S T A V E : Type}

structure Grammar (S T A : Type) where
  src : T → S
  parts : T → List (S ⊕ A)
  root : S → Prop
  height : S → ℕ
  down : ∀ t s, Sum.inl s ∈ parts t → height s < height (src t)

/-- Expand a forest, remembering the rules in preorder and its word. -/
inductive Derives (G : Grammar S T A) : List (S ⊕ A) → List T → List A → Prop
  | nil : Derives G [] [] []
  | letter (a : A) {ps ts w} (tail : Derives G ps ts w) :
      Derives G (.inr a :: ps) ts (a :: w)
  | child (t : T) {ps ts us w x} (head : Derives G (G.parts t) ts w)
      (tail : Derives G ps us x) :
      Derives G (.inl (G.src t) :: ps) (t :: (ts ++ us)) (w ++ x)

def Accepted (G : Grammar S T A) (ts : List T) (w : List A) : Prop :=
  ∃ s, G.root s ∧ Derives G [.inl s] ts w

structure Graph (V E A : Type) where
  src : E → V
  dst : E → V
  label : E → A
  initial : V → Prop
  final : V → Prop

inductive Walk (H : Graph V E A) : V → List E → V → Prop
  | nil (u) : Walk H u [] u
  | cons (e) {es v} (tail : Walk H (H.dst e) es v) :
      Walk H (H.src e) (e :: es) v

def Accepts (H : Graph V E A) (es : List E) : Prop :=
  ∃ u v, H.initial u ∧ H.final v ∧ Walk H u es v

variable {H : Graph V E A} {u v w : V} {es fs : List E}

theorem Walk.append (h : Walk H u es v) (g : Walk H v fs w) : Walk H u (es ++ fs) w := by
  induction h with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem Walk.split (h : Walk H u (es ++ fs) v) :
    ∃ z, Walk H u es z ∧ Walk H z fs v := by
  induction es generalizing u with
  | nil => exact ⟨_, .nil _, h⟩
  | cons e es ih =>
    cases h with
    | cons _ hn =>
      obtain ⟨z, hl, hr⟩ := ih hn
      exact ⟨z, .cons e hl, hr⟩

/-- For a fixed rule and its first vertex, each child selects an exit.
Each letter selects one matching outgoing arc. -/
def Plan (H : Graph V E A) : List (S ⊕ A) → V → Type
  | [], _ => Unit
  | .inl _ :: ps, _ => Σ z : V, Plan H ps z
  | .inr a :: ps, u => Σ e : {e // H.src e = u ∧ H.label e = a}, Plan H ps (H.dst e.1)

abbrev State (S V : Type) := S × V × V
abbrev Rule (G : Grammar S T A) (H : Graph V E A) :=
  Σ t : T, Σ u : V, Plan H (G.parts t) u

variable (H : Graph V E A)

def endAt : (ps : List (S ⊕ A)) → (u : V) → Plan H ps u → V
  | [], u, _ => u
  | .inl _ :: ps, _, p => endAt ps p.1 p.2
  | .inr _ :: ps, _, p => endAt ps (H.dst p.1.1) p.2

def emit : (ps : List (S ⊕ A)) → (u : V) → Plan H ps u → List (State S V ⊕ E)
  | [], _, _ => []
  | .inl s :: ps, u, p => .inl (s,u,p.1) :: emit ps p.1 p.2
  | .inr _ :: ps, _, p => .inr p.1.1 :: emit ps (H.dst p.1.1) p.2

def forget : State S V ⊕ E → S ⊕ A
  | .inl x => .inl x.1
  | .inr e => .inr (H.label e)

theorem forget_emit (ps : List (S ⊕ A)) (u : V) (p : Plan H ps u) :
    (emit H ps u p).map (forget H) = ps := by
  induction ps generalizing u with
  | nil => rfl
  | cons z ps ih =>
    cases z with
    | inl s => rw [emit, List.map_cons, ih]; rfl
    | inr a => rw [emit, List.map_cons, ih, forget, p.1.2.2]

variable (G : Grammar S T A)

def product : Grammar (State S V) (Rule G H) E where
  src q := (G.src q.1, q.2.1, endAt H (G.parts q.1) q.2.1 q.2.2)
  parts q := emit H (G.parts q.1) q.2.1 q.2.2
  root s := G.root s.1 ∧ H.initial s.2.1 ∧ H.final s.2.2
  height s := G.height s.1
  down q s hs := by
    apply G.down q.1 s.1
    rw [← forget_emit H (G.parts q.1) q.2.1 q.2.2]
    exact List.mem_map_of_mem (f := forget H) hs


/-- The immediate parts form a chain even before any child is expanded. -/
inductive Chain (H : Graph V E A) : V → List (State S V ⊕ E) → V → Prop
  | nil (u : V) : Chain H u [] u
  | arc (e : E) {ps : List (State S V ⊕ E)} {v : V} (tail : Chain H (H.dst e) ps v) :
      Chain H (H.src e) (.inr e :: ps) v
  | child (s : S) (u : V) {z : V} {ps : List (State S V ⊕ E)} {v : V} (tail : Chain H z ps v) :
      Chain H u (.inl (s,u,z) :: ps) v

theorem chain_emit (ps : List (S ⊕ A)) (u : V) (p : Plan H ps u) :
    Chain H u (emit H ps u p) (endAt H ps u p) := by
  induction ps generalizing u with
  | nil => exact .nil _
  | cons z ps ih =>
    cases z with
    | inl s => exact .child s u (ih _ _)
    | inr a =>
      rcases p with ⟨⟨e,he,_⟩,q⟩
      subst u
      exact .arc e (ih _ q)

variable {H G}

theorem project_derivation {ps ts es} (h : Derives (product H G) ps ts es) :
    Derives G (ps.map (forget H)) (ts.map Sigma.fst) (es.map H.label) := by
  induction h with
  | nil => exact .nil
  | letter e _ ih => exact .letter (H.label e) ih
  | child t _ _ ih ih' =>
    simp only [product, forget_emit] at ih
    simp only [List.map_cons, List.map_append]
    exact .child t.1 ih ih'

theorem walk_of_chain {ps ts es} (h : Derives (product H G) ps ts es)
    {u v} (hc : Chain H u ps v) : Walk H u es v := by
  induction h generalizing u v with
  | nil => cases hc; exact .nil _
  | letter e _ ih =>
    cases hc with
    | arc e tail => exact .cons e (ih tail)
  | child t _ _ ih ih' =>
    cases hc with
    | child _ _ tail =>
      exact (ih (chain_emit H (G.parts t.1) t.2.1 t.2.2)).append (ih' tail)

theorem project {ts : List (Rule G H)} {es}
    (h : Accepted (product H G) ts es) :
    Accepted G (ts.map Sigma.fst) (es.map H.label) ∧ Accepts H es := by
  obtain ⟨⟨s,u,v⟩,⟨hs,hi,hf⟩,hd⟩ := h
  exact ⟨⟨s,hs,project_derivation hd⟩,u,v,hi,hf,walk_of_chain hd (.child s u (.nil _))⟩

private theorem split_letters {es : List E} {a b : List A}
    (eq : es.map H.label = a ++ b) :
    ∃ l r, es = l ++ r ∧ l.map H.label = a ∧ r.map H.label = b := by
  refine ⟨es.take a.length, es.drop a.length, (List.take_append_drop ..).symm, ?_, ?_⟩
  · rw [List.map_take, eq, List.take_left]
  · rw [List.map_drop, eq, List.drop_left]

/-- Every derivation lifts over every path spelling its word. The
result remembers the complete arc sequence and the original rules. -/
theorem lift_forest {ps ts x} (d : Derives G ps ts x) {u v es}
    (hw : Walk H u es v) (eq : es.map H.label = x) :
    ∃ (p : Plan H ps u) (zs : List (Rule G H)), endAt H ps u p = v ∧
      zs.map Sigma.fst = ts ∧ Derives (product H G) (emit H ps u p) zs es := by
  induction d generalizing u v es with
  | nil =>
    have : es = [] := List.map_eq_nil_iff.mp eq
    subst es
    cases hw
    exact ⟨(),[],rfl,rfl,.nil⟩
  | letter a _ ih =>
    cases hw with
    | nil => contradiction
    | cons e tail =>
      obtain ⟨ha,hx⟩ := List.cons.inj eq
      obtain ⟨p,zs,hv,ht,hd⟩ := ih tail hx
      exact ⟨⟨⟨e,rfl,ha⟩,p⟩,zs,hv,ht,.letter e hd⟩
  | child t _ _ ih ih' =>
    obtain ⟨l,r,rfl,hl,hr⟩ := split_letters eq
    obtain ⟨z,hL,hR⟩ := hw.split
    obtain ⟨p,ls,hz,rfl,hp⟩ := ih hL hl
    subst z
    obtain ⟨q,rs,hv,rfl,hq⟩ := ih' hR hr
    let T : Rule G H := ⟨t,u,p⟩
    refine ⟨⟨_,q⟩,T :: (ls ++ rs),hv,?_,.child T hp hq⟩
    rw [List.map_cons, List.map_append]

theorem lift_accepted {ts : List T} {es : List E}
    (hd : Accepted G ts (es.map H.label)) (hp : Accepts H es) :
    ∃ zs, Accepted (product H G) zs es ∧ zs.map Sigma.fst = ts := by
  obtain ⟨s,hs,hd⟩ := hd
  obtain ⟨u,v,hu,hv,hw⟩ := hp
  obtain ⟨⟨z,q⟩,zs,hz,he,h⟩ := lift_forest hd hw rfl
  change z = v at hz
  subst z
  exact ⟨zs,⟨(s,u,v),⟨hs,hu,hv⟩,h⟩,he⟩

/-- Theorem 15, agreement on the entire word in both directions. -/
theorem common_word (G : Grammar S T A) (H : Graph V E A) (ts : List T) (es : List E) :
    (∃ zs, Accepted (product H G) zs es ∧ zs.map Sigma.fst = ts) ↔
      Accepted G ts (es.map H.label) ∧ Accepts H es := by
  constructor
  · rintro ⟨zs,h,rfl⟩
    exact project h
  · exact fun ⟨hd,hp⟩ => lift_accepted hd hp


/-! ## Additive outputs -/

section Output
variable {M : Type} [AddCommMonoid M]

/-- Each arc fee is charged directly at the rule containing that letter.
Fees for child occurrences are already included in their own rules. -/
def fees (f : A → M) (ps : List (S ⊕ A)) : M :=
  (ps.map (Sum.elim (fun _ => 0) f)).sum

def output (G : Grammar S T A) (H : Graph V E A) (g : T → M) (f : E → M)
    (q : Rule G H) : M :=
  g q.1 + fees f ((product H G).parts q)

theorem fees_eq {ps ts es} (d : Derives (product H G) ps ts es)
    (g : T → M) (f : E → M) :
    (ts.map (output G H g f)).sum + fees f ps =
      ((ts.map Sigma.fst).map g).sum + (es.map f).sum := by
  induction d with
  | nil => simp [fees]
  | @letter e ps ts es _ ih =>
    rw [show fees f (.inr e :: ps) = f e + fees f ps by simp [fees],
      add_left_comm, ih, List.map_cons, List.sum_cons, add_left_comm]
  | @child t ps ts us w x _ _ ih ih' =>
    rw [show fees f (.inl ((product H G).src t) :: ps) = fees f ps by simp [fees]]
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    rw [show output G H g f t = g t.1 + fees f ((product H G).parts t) from rfl]
    calc
      _ = g t.1 + (((ts.map (output G H g f)).sum + fees f ((product H G).parts t)) +
                    ((us.map (output G H g f)).sum + fees f ps)) := by ac_rfl
      _ = _ := by rw [ih,ih']; ac_rfl

theorem additive {ts es} (d : Accepted (product H G) ts es) (g : T → M) (f : E → M) :
    (ts.map (output G H g f)).sum =
      ((ts.map Sigma.fst).map g).sum + (es.map f).sum := by
  obtain ⟨_,_,hd⟩ := d
  simpa [fees] using fees_eq hd g f

end Output

/-! ## Number of states and rules -/
section Sizes
variable [Fintype V] [Fintype E]

noncomputable instance planFintype (H : Graph V E A) (ps : List (S ⊕ A)) (u : V) :
    Fintype (Plan H ps u) := by
  classical
  induction ps generalizing u with
  | nil => rw [Plan]; infer_instance
  | cons z ps ih =>
    letI := ih
    cases z <;> rw [Plan] <;> infer_instance

theorem card_states [Fintype S] :
    Fintype.card (State S V) = Fintype.card S * Fintype.card V ^ 2 := by
  simp [State, Fintype.card_prod, sq]


/-- The outdegree counts arcs, including distinct arcs with the same label. -/
def OutdegreeLE (H : Graph V E A) (d : ℕ) : Prop :=
  ∀ u, ∀ es : Finset E, (∀ e ∈ es, H.src e = u) → es.card ≤ d

/-- When letters include their positions, it is enough to count matching arcs. -/
def MatchingLE (H : Graph V E A) (d : ℕ) : Prop :=
  ∀ u a, ∀ es : Finset E, (∀ e ∈ es, H.src e = u ∧ H.label e = a) → es.card ≤ d

theorem plan_card {d : ℕ} (h : MatchingLE H d) (ps : List (S ⊕ A)) (u : V) :
    Fintype.card (Plan H ps u) ≤ max (Fintype.card V) d ^ ps.length := by
  classical
  induction ps generalizing u with
  | nil =>
    have e : Plan H ([] : List (S ⊕ A)) u ≃ Unit := Equiv.refl _
    rw [Fintype.card_congr e]; simp
  | cons z ps ih =>
    rw [List.length_cons, pow_succ']
    cases z with
    | inl s =>
      have e : Plan H (.inl s :: ps) u ≃ (Σ v : V, Plan H ps v) := Equiv.refl _
      rw [Fintype.card_congr e, Fintype.card_sigma]
      apply le_trans (sum_le_sum (s := univ) (fun v _ => ih v))
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (le_max_left _ _)
    | inr a =>
      let J := {e : E // H.src e = u ∧ H.label e = a}
      have hj : Fintype.card J ≤ d := by
        unfold J
        rw [Fintype.card_subtype]
        exact h u a _ fun e he => (mem_filter.mp he).2
      have e : Plan H (.inr a :: ps) u ≃ (Σ b : J, Plan H ps (H.dst b.1)) := Equiv.refl _
      rw [Fintype.card_congr e, Fintype.card_sigma]
      apply le_trans (sum_le_sum (s := (univ : Finset J)) (fun b _ => ih (H.dst b.1)))
      rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hj.trans (le_max_right _ _))

theorem matching_rule_card [Fintype T] [Nonempty V] {d r : ℕ}
    (h : MatchingLE H d) (hr : ∀ t, (G.parts t).length ≤ r) :
    Fintype.card (Rule G H) ≤
      Fintype.card T * Fintype.card V * max (Fintype.card V) d ^ r := by
  have hp : 0 < max (Fintype.card V) d := lt_of_lt_of_le Fintype.card_pos (le_max_left _ _)
  unfold Rule
  rw [Fintype.card_sigma, mul_assoc]
  apply le_trans _ (le_of_eq (show
    ∑ _ : T, Fintype.card V * max (Fintype.card V) d ^ r =
      Fintype.card T * (Fintype.card V * max (Fintype.card V) d ^ r) by
        rw [sum_const,card_univ,smul_eq_mul]))
  refine sum_le_sum fun t _ => ?_
  rw [Fintype.card_sigma]
  apply le_trans _ (le_of_eq (show ∑ _ : V, max (Fintype.card V) d ^ r =
    Fintype.card V * max (Fintype.card V) d ^ r by rw [sum_const, card_univ, smul_eq_mul]))
  exact sum_le_sum fun v _ => (plan_card h _ v).trans (Nat.pow_le_pow_right hp (hr t))

theorem rule_card [Fintype T] [Nonempty V] {d r : ℕ}
    (h : OutdegreeLE H d) (hr : ∀ t, (G.parts t).length ≤ r) :
    Fintype.card (Rule G H) ≤
      Fintype.card T * Fintype.card V * max (Fintype.card V) d ^ r :=
  matching_rule_card (fun u _ es he => h u es (fun e hmem => (he e hmem).1)) hr

end Sizes


/-! ## The decoration of a given derivation along a given path is unique. -/

theorem emit_injective (H : Graph V E A) (ps : List (S ⊕ A)) (u : V) :
    Function.Injective (emit H ps u) := by
  induction ps generalizing u with
  | nil => intro p q _; cases p; cases q; rfl
  | cons z ps ih =>
    cases z with
    | inl s =>
      rintro ⟨v,p⟩ ⟨w,q⟩ h
      simp only [emit, List.cons.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨_,_,rfl⟩,hp⟩ := h
      rw [ih _ hp]
    | inr a =>
      rintro ⟨⟨e,he⟩,p⟩ ⟨⟨f,hf⟩,q⟩ h
      simp only [emit, List.cons.injEq, Sum.inr.injEq] at h
      obtain ⟨rfl,hp⟩ := h
      rw [ih _ hp]

private theorem Chain.arc_tail {u v : V} {e : E} {ps : List (State S V ⊕ E)}
    (h : Chain H u (.inr e :: ps) v) : Chain H (H.dst e) ps v := by
  cases h with | arc e tail => exact tail

theorem unique_forest {ps ts es} (d : Derives (product H G) ps ts es)
    {u v} (hc : Chain H u ps v)
    {qs zs fs v'} (d' : Derives (product H G) qs zs fs) (hc' : Chain H u qs v')
    (hp : ps.map (forget H) = qs.map (forget H))
    {l r : List T} (hr : ts.map Sigma.fst ++ l = zs.map Sigma.fst ++ r)
    {x y : List E} (hw : es ++ x = fs ++ y) :
    ps = qs ∧ ts = zs ∧ es = fs ∧ v = v' ∧ l = r ∧ x = y := by
  induction d generalizing u v qs zs fs v' l r x y with
  | nil =>
    cases d' <;> simp at hp
    cases hc
    cases hc'
    exact ⟨rfl,rfl,rfl,rfl,hr,hw⟩
  | letter e tail ih =>
    cases d' with
    | nil | child => simp [forget] at hp
    | letter f tail' =>
      simp only [List.cons_append, List.cons.injEq] at hw
      obtain ⟨rfl,hw⟩ := hw
      obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
        ih hc.arc_tail tail' hc'.arc_tail (List.cons.inj hp).2 hr hw
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | child q head tail ih ih' =>
    cases d' with
    | nil | letter => simp [forget] at hp
    | child q' head' tail' =>
      rcases q with ⟨t,a,p⟩
      rcases q' with ⟨t',a',p'⟩
      simp only [List.map_cons, List.cons_append, List.map_append,
        List.append_assoc, List.cons.injEq] at hr
      obtain ⟨rfl,hr⟩ := hr
      cases hc with
      | child _ _ h =>
        cases hc' with
        | child _ _ h' =>
          rw [List.append_assoc,List.append_assoc] at hw
          obtain ⟨he,hz,hf,_,hl,hx⟩ := ih (chain_emit H (G.parts t) a p)
            head' (chain_emit H (G.parts t) a p') (by simp only [product, forget_emit]) hr hw
          have hpp : p = p' := emit_injective H (G.parts t) a he
          subst p'
          obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ih' h tail' h' (List.cons.inj hp).2 hl hx
          subst_vars
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


/-- The entry vertex is part of the path data even for a path of length zero. -/
theorem common_word_unique (G : Grammar S T A) (H : Graph V E A)
    (s : S) (u v : V) (ts : List T) (es : List E) :
    (∃! zs, Derives (product H G) [.inl (s,u,v)] zs es ∧ zs.map Sigma.fst = ts) ↔
      Derives G [.inl s] ts (es.map H.label) ∧ Walk H u es v := by
  constructor
  · rintro ⟨zs,⟨d,rfl⟩,_⟩
    exact ⟨project_derivation d,walk_of_chain d (.child s u (.nil _))⟩
  · rintro ⟨d,h⟩
    obtain ⟨⟨z,q⟩,zs,hz,rfl,hz'⟩ := lift_forest d h rfl
    change z = v at hz
    subst z
    change Derives (product H G) [.inl (s,u,v)] zs es at hz'
    refine ⟨zs,⟨hz',rfl⟩,?_⟩
    rintro ws ⟨hws,he⟩
    exact (unique_forest hws (.child s u (.nil _)) hz' (.child s u (.nil _)) rfl
      (congrArg (· ++ []) he) (rfl : es ++ [] = es ++ [])).2.1


/-! ## Prescribed positions

When a letter is prescribed at a particular position, we include the
position in the letter (for example one can take the alphabet ℕ × A).
An index in W identifies a vertex within its own layer. We show why
the same index can be used again in every other layer. -/

variable {W : Type}

/-- Consecutive parts meet at their boundary positions. -/
inductive Span {B : Type} (first last : B → ℕ) : ℕ → List B → ℕ → Prop
  | nil (i) : Span first last i [] i
  | cons (b : B) {ps j} (tail : Span first last (last b) ps j) :
      Span first last (first b) (b :: ps) j

theorem Span.append {B : Type} {first last : B → ℕ} {i j k : ℕ} {ps qs : List B}
    (h : Span first last i ps j) (g : Span first last j qs k) :
    Span first last i (ps ++ qs) k := by
  induction h with
  | nil => exact g
  | cons b _ ih => exact .cons b (ih g)

structure Positions (G : Grammar S T A) (pos : A → ℕ) (n : ℕ) where
  entry : S → ℕ
  exit : S → ℕ
  root : ∀ s, G.root s → entry s = 0 ∧ exit s = n
  aligned : ∀ t, Span (Sum.elim entry pos) (Sum.elim exit (fun a => pos a + 1))
    (entry (G.src t)) (G.parts t) (exit (G.src t))

variable {pos : A → ℕ} {n : ℕ}

theorem Positions.span (P : Positions G pos n) {ps ts w} (d : Derives G ps ts w)
    {i j : ℕ} (hp : Span (Sum.elim P.entry pos) (Sum.elim P.exit (fun a => pos a + 1))
      i ps j) : Span pos (fun a => pos a + 1) i w j := by
  induction d generalizing i j with
  | nil => cases hp; exact .nil _
  | letter a _ ih =>
    cases hp with
    | cons _ tail => exact .cons a (ih tail)
  | child t _ _ ih ih' =>
    cases hp with
    | cons _ tail => exact (ih (P.aligned t)).append (ih' tail)

theorem Positions.word (P : Positions G pos n) {ts w} (d : Accepted G ts w) :
    Span pos (fun a => pos a + 1) 0 w n := by
  obtain ⟨s,hs,d⟩ := d
  obtain ⟨h0,hn⟩ := P.root s hs
  rw [← hn, ← h0]
  exact P.span d (.cons (Sum.inl s) (.nil _))

structure Layers (H : Graph V E A) (pos : A → ℕ) (n : ℕ) (W : Type) where
  level : V → ℕ
  index : V → W
  identify : ∀ u v, level u = level v → index u = index v → u = v
  start : ∀ u, H.initial u → level u = 0
  stop : ∀ v, H.final v → level v = n
  before : ∀ e, level (H.src e) = pos (H.label e)
  after : ∀ e, level (H.dst e) = pos (H.label e) + 1

def Layers.compress (L : Layers H pos n W) : Graph W E A where
  src e := L.index (H.src e)
  dst e := L.index (H.dst e)
  label := H.label
  initial a := ∃ u, H.initial u ∧ L.index u = a
  final b := ∃ v, H.final v ∧ L.index v = b


theorem Layers.matching (L : Layers H pos n W) {d : ℕ} (h : OutdegreeLE H d) :
    MatchingLE L.compress d := by
  intro a c es he
  by_cases hn : es.Nonempty
  · obtain ⟨e,he'⟩ := hn
    refine h (H.src e) es fun f hf => L.identify _ _ ?_ ?_
    · rw [L.before, L.before]
      exact congrArg pos ((he f hf).2.trans (he e he').2.symm)
    · exact (he f hf).1.trans (he e he').1.symm
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem Layers.compress_walk (L : Layers H pos n W) (h : Walk H u es v) :
    Walk L.compress (L.index u) es (L.index v) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem Layers.expand_walk (L : Layers H pos n W) {a b : W}
    (h : Walk L.compress a es b) {i j : ℕ}
    (hw : Span pos (fun c => pos c + 1) i (es.map H.label) j)
    (hu : L.index u = a) (hi : L.level u = i) :
    ∃ v, Walk H u es v ∧ L.index v = b ∧ L.level v = j := by
  induction h generalizing i u with
  | nil =>
    cases hw
    exact ⟨u,.nil _,hu,hi⟩
  | cons e _ ih =>
    cases hw with
    | cons _ tail =>
      have : u = H.src e := L.identify _ _ (hi.trans (L.before e).symm) hu
      subst u
      obtain ⟨v,hv,hb,hj⟩ := ih tail rfl (L.after e)
      exact ⟨v,.cons e hv,hb,hj⟩

theorem Layers.accepts (L : Layers H pos n W)
    (hw : Span pos (fun c => pos c + 1) 0 (es.map H.label) n) :
    Accepts L.compress es ↔ Accepts H es := by
  constructor
  · rintro ⟨a,b,⟨u,hu,ha⟩,⟨v,hv,hb⟩,h⟩
    obtain ⟨z,hz,hb',hn⟩ := L.expand_walk h hw ha (L.start u hu)
    have : z = v := L.identify _ _ (hn.trans (L.stop v hv).symm) (hb'.trans hb.symm)
    subst z
    exact ⟨u,v,hu,hv,hz⟩
  · rintro ⟨u,v,hu,hv,h⟩
    exact ⟨_,_,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,L.compress_walk h⟩

theorem common_word_layers (P : Positions G pos n) (L : Layers H pos n W)
    (ts : List T) (es : List E) :
    (∃ zs, Accepted (product L.compress G) zs es ∧ zs.map Sigma.fst = ts) ↔
      Accepted G ts (es.map H.label) ∧ Accepts H es := by
  rw [common_word]
  exact ⟨fun ⟨d,h⟩ => ⟨d,(L.accepts (P.word d)).mp h⟩,
    fun ⟨d,h⟩ => ⟨d,(L.accepts (P.word d)).mpr h⟩⟩

theorem rule_card_layers [Fintype W] [Nonempty W] [Fintype T] [Fintype E]
    (L : Layers H pos n W) {d r : ℕ} (h : OutdegreeLE H d)
    (hr : ∀ t, (G.parts t).length ≤ r) :
    Fintype.card (Rule G L.compress) ≤
      Fintype.card T * Fintype.card W * max (Fintype.card W) d ^ r :=
  matching_rule_card (L.matching h) hr



/-- A bound on the number of vertices per layer supplies the indices. -/
noncomputable def Layers.ofWidth [Fintype V] {w : ℕ} (level : V → ℕ)
    (hw : ∀ i, Fintype.card {v // level v = i} ≤ w)
    (start : ∀ u, H.initial u → level u = 0)
    (stop : ∀ v, H.final v → level v = n)
    (before : ∀ e, level (H.src e) = pos (H.label e))
    (after : ∀ e, level (H.dst e) = pos (H.label e) + 1) :
    Layers H pos n (Fin w) := by
  let f : ∀ i, {v // level v = i} ↪ Fin w :=
    fun i => (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hw i))
  refine ⟨level,fun v => f (level v) ⟨v,rfl⟩,?_,start,stop,before,after⟩
  have aux : ∀ i j (x : {v // level v = i}) (y : {v // level v = j}),
      i = j → f i x = f j y → x.1 = y.1 := by
    rintro i j x y rfl h
    exact congrArg Subtype.val ((f i).injective h)
  intro u v hl he
  exact aux _ _ ⟨u,rfl⟩ ⟨v,rfl⟩ hl he

end IntervalSums.CutCommonWord
