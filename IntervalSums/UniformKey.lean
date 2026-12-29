/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.UniformCodec
public import IntervalSums.UniformKeySize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the packet header from the two bin replies

The layout may ask about all physical endpoints simultaneously. The
test at each slot uses the public tag, two length exponents and the
relative origin. Neither the objective nor a bin boundary is part
of the stored index.
-/
namespace IntervalSums.Upper.Uniform
open Classical ShortHeader NamedKey NamedKey.ExpandedPositions Comparison
  TurnRead.Physical.Direct
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m P e H : ℕ} {I : Type} [Fintype I]

abbrev FullKey (n m P e : ℕ) := ShortHeader.Family n m P (ExpandedPositions.width e m)

def stub (x : Code n m P) : Stub n m := (x.1,x.2.1,x.2.2.1)

def skeleton (x : FullKey n m P e) : Skeleton n m e :=
  fun i => (x i.1 i.2).map stub

def fill (P : ℕ) (u : Stub n m) : Code n m P :=
  (u.1,u.2.1,u.2.2,EndpointMode.clip m P 0,EndpointMode.clip m P 0)

def vacant (P : ℕ) (u : Skeleton n m e) : FullKey n m P e :=
  fun j k => (u (j,k)).map (fill P)

theorem skeleton_vacant (P : ℕ) (u : Skeleton n m e) :
    skeleton (vacant P u) = u := by
  funext i
  simp only [skeleton,vacant,Prod.mk.eta]
  cases u i <;> rfl

variable (level : Fin e → Source m → ℕ) (ref : Fin e → Source m → ℝ)

def points (x : FullKey n m P e) (b : Location m e × Bool) : Number (digits n) :=
  match address (e := e) b.1.1 b.1.2, x b.1.1 b.1.2 with
  | some (a,i), some w =>
    let v := ShortHeader.decode w (ref a i)
    Site.number n (if b.2 then v.last.lo else v.first.lo)
  | _, _ => Site.number n 0

variable (D : Heights n I H) (α : I → ℝ)
def thresholds (u : Skeleton n m e) (b : Location m e × Bool) : Incidences (I × Bool) :=
  match address (e := e) b.1.1 b.1.2, u b.1 with
  | some (a,i), some w =>
    let v := ShortHeader.decode (fill 0 w) (ref a i)
    Site.incidence D α m (level a i) v.origin (2^v.common)
  | _, _ => Site.incidence D α m 0 0 0

omit [Fintype I] in
theorem thresholds_count (u : Skeleton n m e) (b : Location m e × Bool) :
    (thresholds level ref D α u b).count = scale n m := by
  unfold thresholds
  split <;> rfl

variable (s : Site.CoverSeed n m)
def newKey (x : FullKey n m P e) : FullKey n m P e :=
  (EndpointMode.coded (Site.rule D α s)).encode level ref x

set_option maxHeartbeats 650000 in
theorem newKey_congr (x y : FullKey n m P e) (hk : skeleton x = skeleton y)
    (ht : replies s (thresholds level ref D α (skeleton x)) (points ref x) =
      replies s (thresholds level ref D α (skeleton x)) (points ref y)) :
    newKey level ref D α s x = newKey level ref D α s y := by
  funext j k
  have he := congrFun hk (j,k)
  change (x j k).map stub = (y j k).map stub at he
  simp only [newKey,EndpointMode.encode]
  cases ha : address (e := e) j k with
  | none => rfl
  | some t =>
    obtain ⟨a,i⟩ := t
    have hl := congrFun ht ((j,k),false)
    have hu := congrFun ht ((j,k),true)
    cases hx : x j k with
    | none =>
      rw [hx] at he
      cases hy : y j k <;> simp [hy] at he ⊢
    | some v =>
      cases hy : y j k with
      | none => simp [hx,hy] at he
      | some w =>
        simp only [hx,hy,Option.map_some,Option.some.injEq] at he
        simp only [replies,thresholds,skeleton,points,ha,hx,hy,Option.map_some,if_true,
          Bool.false_eq_true,if_false] at hl hu
        rcases v with ⟨tag,f,o,p⟩
        rcases w with ⟨tag',f',o',q⟩
        simp only [stub,Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        simp only [Option.map_some,Option.some.injEq,EndpointMode.recode,Prod.mk.injEq]
        simp only [stub,fill,ShortHeader.decode] at hl hu
        refine ⟨trivial,trivial,trivial,Site.replace_congr D α s s P (level a i)
          (ShortHeader.decode (n := n) (m := m) (P := P) (tag,f,o,p) (ref a i))
          (ShortHeader.decode (n := n) (m := m) (P := P) (tag,f,o,q) (ref a i)) rfl rfl ?_ ?_⟩
        · simp only [ShortHeader.decode]; exact hl
        · simp only [ShortHeader.decode]; exact hu

end
end IntervalSums.Upper.Uniform

