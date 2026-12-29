/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactMasks
public import IntervalSums.UpperParameters

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Failed endpoint certificates on actual blocks

A missed incidence has its entire increment in a boundary cell. In
physical coordinates the mesh is one, so this never happens. In
weighted coordinates we bound the total incidence weight for each
source, target and distance directly from the two absolute cells.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Finset RankData
noncomputable section

variable {n H m M : ℕ} {S A I Z : Type} [Fintype I] (R : RankData n H)
    (d : Heights n I H) (h i j : ℕ) (l : Fin (Full.cap m))

def lengthAt (i : ℕ) := d.T h ((R.block h i).hi+1) - d.T h (R.block h i).lo

def widthAt := IntervalSums.Grid.width (max (lengthAt R d h i) (lengthAt R d h j))

theorem lengthAt_pos : 1 ≤ lengthAt R d h i := by
  have he := ((d.separated h).strict.monotone (Nat.succ_le_succ (R.block h i).nonempty))
  have hs := d.separated h (R.block h i).lo
  unfold lengthAt
  linarith

theorem widthAt_le :
    widthAt R d h i j ≤ 2 * max (lengthAt R d h i) (lengthAt R d h j) :=
  IntervalSums.Grid.width_le ((lengthAt_pos R d h i).trans (le_max_left ..))

theorem widthAt_physical (hn : 0 < n) (hw : d.weighted = false) :
    widthAt R d h i j ≤ 8 * n := by
  have he (v : ℕ) : lengthAt R d h v ≤ 2 * n := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (R.block_hi h v)
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    simp [lengthAt,Heights.T,hw]
    linarith [Nat.cast_nonneg (α := ℝ) (R.block h v).lo]
  exact (widthAt_le R d h i j).trans (by
    linarith [max_le (he i) (he j),Nat.cast_nonneg (α := ℝ) n])

theorem absolute_cells (M : ℕ) :
    let c := Cuts.absoluteCells R h i j (d.T h) l M
    c.1.Contains (d.T h (R.block h i).lo) ∧ c.2.Contains (d.T h ((R.block h i).hi+1)) := by
  have hl := (d.start h).ge.trans ((d.separated h).strict.monotone (Nat.zero_le (R.block h i).lo))
  have hr := (d.separated h).strict.monotone (Nat.le_succ_of_le (R.block h i).nonempty)
  exact ShortHeader.placed M (l,0,0) (span := max (lengthAt R d h i) (lengthAt R d h j)) hl hr

theorem cert_failure (u : Fin (n+1)) (hf : ¬ certAt R d h j u l M) :
    let c := Cuts.absoluteCells R h (R.index h u) j (d.T h) l M
    c.1.Entire (d.T h) u.val ∨ c.2.Entire (d.T h) u.val := by
  intro c
  obtain ⟨hl,hr⟩ := absolute_cells R d h (R.index h u) j l M
  exact Anchor.failure (d.separated h) hl hr ((R.mem_block (R.index_mem _ _) _).mpr rfl)
    (fun hc => hf ⟨c,rfl,hc⟩)

theorem cert_physical {Q : ℝ} (hn : 0 < n) (hw : d.weighted = false)
    (hQ : 1 ≤ Q) (hcover : Q ≤ 2^m) (hphys : (n:ℝ)/Q ≤ 2^M)
    (hl : l.val / 2 < m) (u : Fin (n+1)) :
    certAt R d h j u l M := by
  have hq : 2 ≤ Full.resolution m l.val := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m - l.val/2)
  have he := physical_mesh hQ hcover (widthAt_physical R d h (R.index h u) j hn hw)
    hphys l.isLt hq
  have hmesh : ShortHeader.mesh M (l,0,0) (widthAt R d h (R.index h u) j) ≤ 1 := by
    apply max_le le_rfl
    have hp : (0:ℝ) < Full.resolution m l.val := Nat.cast_pos.mpr (by omega)
    exact (div_le_one (pow_pos hp _)).mpr he
  by_contra hf
  rcases cert_failure R d h j l u hf with h|h <;> exact (h.wide (d.separated _)).not_ge hmesh

theorem lost_physical {Q : ℝ} {P : Instance n A S I Z} (hn : 0 < n) (hw : d.weighted = false)
    (hQ : 1 ≤ Q) (hcover : Q ≤ 2^m) (hphys : (n:ℝ)/Q ≤ 2^M) (z : Z) :
    ¬ Lost R P d m M z := by
  rintro ⟨b,l,hl,_,h⟩
  exact h (cert_physical R d _ _ l hn hw hQ hcover hphys hl _)

def missing (M : ℕ) (x : I × Bool) :=
  let c := Cuts.absoluteCells R h i j (d.T h) l M
  ((R.block h i).lo ≤ d.anchor x ∧ d.anchor x ≤ (R.block h i).hi) ∧
    ¬ Anchor.Certified (d.T h) c.1 c.2 (d.anchor x)

theorem lost_missing {P : Instance n A S I Z} (hd : d.query = P.query) (z : Z)
    {b : Bool} (hf : ¬ certAt R d h j (endpointCut P z b) l M) :
    missing R d h (R.index h (endpointCut P z b)) j l M ((P.addr z).index,b) := by
  let a := endpointCut P z b
  have he : d.anchor ((P.addr z).index,b) = a.val := by
    unfold Heights.anchor
    rw [hd]
    cases b <;> rfl
  dsimp only [missing]
  rw [he]
  exact ⟨(R.mem_block (R.index_mem _ _) _).mpr rfl,fun hc => hf ⟨_,rfl,hc⟩⟩

theorem missing_weight (M : ℕ) (hn : 0 < n) (hw : d.weighted = true) (hp : 0 < d.mass h) :
    (∑ x, if missing R d h i j l M x then |d.weight h x| else 0) ≤
      2 * d.mass h * widthAt R d h i j / (n * (Full.resolution m l.val : ℝ)^M) := by
  obtain ⟨ha,hb⟩ := absolute_cells R d h i j l M
  let c := Cuts.absoluteCells R h i j (d.T h) l M
  change c.1.Contains (d.T h _) at ha
  change c.2.Contains (d.T h _) at hb
  have he : d.T h = Anchor.coord n (d.mass h) (d.weight h) d.anchor :=
    funext fun _ => if_pos ⟨hw,hp⟩
  have hw' : c.1.width ≤
      max 1 (widthAt R d h i j / (Full.resolution m l.val : ℝ) ^ D M l.val) := le_rfl
  have hv : c.2.width ≤
      max 1 (widthAt R d h i j / (Full.resolution m l.val : ℝ) ^ D M l.val) := le_rfl
  have heq : (∑ x, if missing R d h i j l M x then |d.weight h x| else 0) =
      ∑ x, if ((R.block h i).lo ≤ d.anchor x ∧ d.anchor x ≤ (R.block h i).hi) ∧
        ¬ Anchor.Certified (d.T h) c.1 c.2 (d.anchor x) then |d.weight h x| else 0 :=
    sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl
  rw [heq]
  rw [he] at ha hb ⊢
  have hq : 1 ≤ (Full.resolution m l.val : ℝ) := by
    exact_mod_cast Nat.two_pow_pos (m-l.val/2)
  exact Anchor.lost_weight _ _ hn hp (IntervalSums.Grid.width_pos _).le hq
    (by unfold D; omega : M ≤ D M l.val) ha hb hw' hv

end
end IntervalSums.TurnRead.Physical
