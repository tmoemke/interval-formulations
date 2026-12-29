/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTokens
public import IntervalSums.MachineFoldPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 12: a binary code with self-delimiting counts
Arbitrarily large multiplicities at a leaf are not expanded. We charge
the bits above the width of C to the total mass.
-/
namespace IntervalSums.Adaptive
open Machine

theorem digits_budget (k C : ℕ) (pos : 0 < C) :
    digits k ≤ digits C + k/C := by
  apply digits_le (Nat.add_pos_left (Nat.succ_pos _) _)
  rw [pow_add]
  have h : k < (k / C + 1) * C := by
    rw [← Nat.div_lt_iff_lt_mul pos]; omega
  apply h.trans_le
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) (Nat.lt_two_pow_self)

theorem div_add (a b C : ℕ) (hc : 0 < C) : a/C + b/C ≤ (a+b)/C := by
  rw [Nat.le_div_iff_mul_le hc,Nat.add_mul]
  exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)

theorem frame_pair {x y a b : Tape} (e : Frame.encode x a = Frame.encode y b) :
    x=y ∧ a=b := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Frame.encode]
  | cons p xs ih =>
    cases y with
    | nil => simp [Frame.encode] at e
    | cons q ys =>
      simp only [Frame.encode,List.cons.injEq,true_and] at e
      have := ih e.2
      exact ⟨by rw [e.1,this.1],this.2⟩

namespace Tree
/-- Each row consumes one subtree slot and produces zero or two more slots. -/
def tokens : Tree → List Tape
  | nil => [[]]
  | node p s l r => (field p ++ field s) :: (l.tokens ++ r.tokens)

def code (t : Tree) := rows t.tokens

@[simp] theorem code_nil : code nil = Frame.encode [] [] := rfl
@[simp] theorem code_node (p s : ℕ) (l r : Tree) :
    (node p s l r).code = Frame.encode (field p ++ field s) (l.code ++ r.code) := by
  simp [code,tokens]

theorem code_prefix {t w : Tree} {a b : Tape} (h : t.code ++ a = w.code ++ b) :
    t = w ∧ a = b := by
  induction t generalizing w a b with
  | nil =>
    cases w with
    | nil => simpa [Frame.encode] using h
    | node p s l r =>
      simp only [code_nil,code_node,frame_append] at h
      have := congrArg List.length (frame_pair h).1
      simp at this
  | node p s l r il ir =>
    cases w with
    | nil =>
      simp only [code_nil,code_node,frame_append] at h
      have := congrArg List.length (frame_pair h).1
      simp at this
    | node q u i j =>
      simp only [code_node,frame_append,List.append_assoc] at h
      obtain ⟨e,hl⟩ := frame_pair h
      obtain ⟨rfl,es⟩ := Codec.nat.prefix_injective (a:=p) (b:=q) e
      have eq : s = u := Codec.nat.injective es
      obtain ⟨rfl,hr⟩ := il hl
      obtain ⟨rfl,rfl⟩ := ir hr
      rw [eq]; exact ⟨rfl,rfl⟩

theorem code_inj : Function.Injective code := fun _ _ e =>
  (code_prefix (a:=[]) (b:=[]) (by rw [e])).1

theorem code_bound (t : Tree) (C : ℕ) (pos : 0 < C) :
    t.code.length ≤ 1 + (8 * digits C + 6) * t.nodes +
      4 * (t.mass true / C + t.mass false / C) := by
  induction t with
  | nil => simp [nodes]
  | node p s l r il ir =>
    have h (d : Bool) : (if d then p else s)/C + l.mass d/C + r.mass d/C ≤
        (node p s l r).mass d/C :=
      (Nat.add_le_add_right (div_add _ _ C pos) _).trans (div_add _ _ C pos)
    have hp := h true
    have hs := h false
    have ep := digits_budget p C pos
    have es := digits_budget s C pos
    simp only [code_node,Frame.length_encode,List.length_append,length_field,nodes,
      Nat.mul_add,Nat.mul_one] at *
    simp only [if_true,Bool.false_eq_true,if_false] at hp hs
    omega
end Tree

def budget (C T : ℕ) :=
  3 + 4*(digits C + T/C) + (8 * digits C + 6) * (5 + 4*(T/C)) + 8*(T/C)

namespace View
def code (v : View) := field v.pre ++ (field v.suf ++ v.tree.code)

theorem code_inj : Function.Injective code := by
  rintro ⟨t,p,s⟩ ⟨r,q,u⟩ eq
  obtain ⟨rfl,e⟩ := Codec.nat.prefix_injective (a:=p) (b:=q) eq
  obtain ⟨rfl,g⟩ := Codec.nat.prefix_injective (a:=s) (b:=u) e
  have et : t = r := Tree.code_inj g
  rw [et]

theorem code_bound {C h T : ℕ} {v : View} (g : v.Valid C h) (hc : 0 < C)
    (bound : ∀ d, v.top d ≤ T) : v.code.length ≤ budget C T := by
  have m (d : Bool) := (g.2 d).trans (bound d)
  have p : v.pre ≤ T := bound true
  have s : v.suf ≤ T := bound false
  have hp := (digits_budget v.pre C hc).trans (Nat.add_le_add_left (Nat.div_le_div_right p) _)
  have hs := (digits_budget v.suf C hc).trans (Nat.add_le_add_left (Nat.div_le_div_right s) _)
  have hm : v.tree.mass true / C ≤ T/C := Nat.div_le_div_right (m true)
  have hn : v.tree.mass false / C ≤ T/C := Nat.div_le_div_right (m false)
  have b : v.tree.nodes ≤ 5 + 4*(T/C) := by
    apply Nat.le_of_mul_le_mul_left _ hc
    have q : T < (T/C+1)*C := by rw [← Nat.div_lt_iff_lt_mul hc]; omega
    rw [Nat.mul_comm C (5 + 4*(T/C)), Nat.add_mul,Nat.mul_assoc]
    rw [Nat.add_mul,one_mul] at q
    have a1 := m true
    have a2 := m false
    have en := Tree.nodes_le g.1
    omega
  have a := Nat.mul_le_mul_left (8 * digits C + 6) b
  have w := v.tree.code_bound C hc
  simp only [code,List.length_append,length_field,budget]
  omega

end View
end IntervalSums.Adaptive
