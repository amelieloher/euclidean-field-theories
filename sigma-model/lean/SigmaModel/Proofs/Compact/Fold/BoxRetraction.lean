module

public import SigmaModel.Statements.Compact.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Compact.Fold.CenteredCast
import Mathlib.Tactic.FinCases

/-!
# CompactBoxRetraction (P2:L1027, L1080)

A return interval of length twice the radius gives a retraction of the coordinate circle.
-/

public section

namespace SigmaModel
open Compact

namespace CompactFold

private def returnIndex (r k : ℕ) : ℕ :=
  if k ≤ 2 * r then k else if k ≤ 4 * r then 4 * r - k else 0

private theorem returnIndex_le (r k : ℕ) : returnIndex r k ≤ 2 * r := by
  unfold returnIndex
  split <;> (try split) <;> omega

private theorem returnIndex_step (r k : ℕ) :
    (returnIndex r (k + 1) : ℤ) - returnIndex r k ∈ Set.Icc (-1 : ℤ) 1 := by
  unfold returnIndex
  simp only [Set.mem_Icc]
  split <;> split <;> (try split) <;> (try split) <;> omega

private theorem returnIndex_wrap (R r : ℕ) (h : 4 * r ≤ R) (hR : 0 < R) :
    returnIndex r (R - 1) ≤ 1 := by
  unfold returnIndex
  split <;> (try split) <;> omega

private def axisIndexAt {R : ℕ} (x : ZMod R) (r : ℕ) (y : ZMod R) : ℕ :=
  (y - x + (r : ZMod R)).val

private def axisRetract {R : ℕ} (x : ZMod R) (r : ℕ) (y : ZMod R) : ZMod R :=
  x - (r : ZMod R) + (returnIndex r (axisIndexAt x r y) : ZMod R)

private theorem axisIndexAt_repr {R : ℕ} [NeZero R] (x y : ZMod R) (r : ℕ) :
    x - (r : ZMod R) + (axisIndexAt x r y : ZMod R) = y := by
  unfold axisIndexAt
  rw [ZMod.natCast_zmod_val]
  abel

private theorem axisRetract_fix {R : ℕ} [NeZero R] (x y : ZMod R) (r : ℕ)
    (h : axisIndexAt x r y ≤ 2 * r) : axisRetract x r y = y := by
  rw [axisRetract, returnIndex, ite_eq_left h, axisIndexAt_repr]

private theorem axisIndexAt_small {R : ℕ} [NeZero R] (x : ZMod R) (r k : ℕ)
    (hk : k < R) : axisIndexAt x r (x - (r : ZMod R) + (k : ZMod R)) = k := by
  unfold axisIndexAt
  rw [show x - (r : ZMod R) + ↑k - x + ↑r = (k : ZMod R) by abel]
  exact ZMod.val_natCast_of_lt hk

private theorem axisRetract_radial {R : ℕ} [NeZero R] (x y : ZMod R) (r : ℕ)
    (hR' : 2 * r < R) :
    (x - axisRetract x r y).valMinAbs.natAbs ≤ (x - y).valMinAbs.natAbs := by
  by_cases h : axisIndexAt x r y ≤ 2 * r
  · rw [axisRetract_fix _ _ _ h]
  have hout : r < (x - y).valMinAbs.natAbs := by
    by_contra! hle
    let a := (x - y).valMinAbs
    let k := ((r : ℤ) - a).toNat
    have hk : (k : ℤ) = (r : ℤ) - a := by
      dsimp [k, a]
      omega
    have hkr : k ≤ 2 * r := by
      dsimp [a] at hk
      omega
    have hy : x - (r : ZMod R) + (k : ZMod R) = y := by
      have hcast := congrArg (fun z : ℤ => (z : ZMod R)) hk
      push_cast at hcast
      rw [ZMod.coe_valMinAbs] at hcast
      rw [hcast]
      abel
    have h' := axisIndexAt_small x r k (by omega : k < R)
    rw [hy] at h'
    omega
  have hin : (x - axisRetract x r y).valMinAbs.natAbs ≤ r := by
    let k := returnIndex r (axisIndexAt x r y)
    have hk : k ≤ 2 * r := returnIndex_le _ _
    have he : x - axisRetract x r y = (((r : ℤ) - k : ℤ) : ZMod R) := by
      unfold axisRetract
      change x - (x - ↑r + ↑k) = _
      push_cast
      abel
    rw [he]
    exact (natAbs_valMinAbs_intCast_le _).trans (by omega)
  omega

private theorem axisRetract_step {R : ℕ} [NeZero R] (x y : ZMod R) (r : ℕ)
    (hR : 4 * r ≤ R) (hR' : 3 ≤ R) :
    (axisRetract x r y - axisRetract x r (y + 1)).valMinAbs.natAbs ≤ 1 := by
  let k := axisIndexAt x r y
  have hk : k < R := ZMod.val_lt _
  have hnext : axisIndexAt x r (y + 1) = (k + 1) % R := by
    unfold axisIndexAt
    rw [show y + 1 - x + (r : ZMod R) = (y - x + ↑r) + 1 by abel, ZMod.val_add]
    have : Fact (1 < R) := ⟨by omega⟩
    rw [ZMod.val_one]
    rfl
  have hd : ((returnIndex r k : ℤ) - returnIndex r ((k + 1) % R)).natAbs ≤ 1 := by
    by_cases h : k + 1 < R
    · rw [Nat.mod_eq_of_lt h]
      have hs := returnIndex_step r k
      simp only [Set.mem_Icc] at hs
      omega
    · have he : k + 1 = R := by omega
      rw [he, Nat.mod_self]
      have hk' : k = R - 1 := by omega
      have hw := returnIndex_wrap R r hR (by omega)
      rw [hk', show returnIndex r 0 = 0 by simp [returnIndex]]
      omega
  have he : axisRetract x r y - axisRetract x r (y + 1) =
      (((returnIndex r k : ℤ) - returnIndex r ((k + 1) % R) : ℤ) : ZMod R) := by
    unfold axisRetract
    rw [hnext]
    change x - ↑r + ↑(returnIndex r k) - (x - ↑r + ↑(returnIndex r ((k + 1) % R))) = _
    push_cast
    abel
  rw [he]
  exact (natAbs_valMinAbs_intCast_le _).trans hd

private theorem ball_of_indices {R : ℕ} (x y : Site R R) (r k l : ℕ)
    (hk : k ≤ 2 * r) (hl : l ≤ 2 * r)
    (hy : y = (x.1 - (r : ZMod R) + (k : ZMod R),
      x.2 - (r : ZMod R) + (l : ZMod R))) : y ∈ ball x r := by
  unfold ball square
  apply Finset.mem_image.mpr
  refine ⟨(k, l), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · rw [hy]
    rfl

private theorem whole_ball {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ)
    (h : R ≤ 2 * r + 1) : y ∈ ball x r := by
  apply ball_of_indices x y r (axisIndexAt x.1 r y.1) (axisIndexAt x.2 r y.2)
  · have := ZMod.val_lt (y.1 - x.1 + (r : ZMod R))
    unfold axisIndexAt
    omega
  · have := ZMod.val_lt (y.2 - x.2 + (r : ZMod R))
    unfold axisIndexAt
    omega
  · exact Prod.ext (axisIndexAt_repr _ _ _).symm (axisIndexAt_repr _ _ _).symm

private theorem proper_ball_index {R : ℕ} [NeZero R] (x y : Site R R) (r : ℕ)
    (hR : 2 * r < R) (hy : y ∈ ball x r) :
    axisIndexAt x.1 r y.1 ≤ 2 * r ∧ axisIndexAt x.2 r y.2 ≤ 2 * r := by
  unfold ball square at hy
  obtain ⟨⟨k, l⟩, hkl, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_product, Finset.mem_range] at hkl
  change axisIndexAt x.1 r (x.1 - ↑r + ↑k) ≤ 2 * r ∧
    axisIndexAt x.2 r (x.2 - ↑r + ↑l) ≤ 2 * r
  rw [axisIndexAt_small _ _ _ (by omega), axisIndexAt_small _ _ _ (by omega)]
  omega

end CompactFold

theorem CompactBoxRetraction.proof : CompactBoxRetraction.Stmt := by
  intro R _ hR x r hr
  by_cases hw : R ≤ 2 * r + 1
  · exact ⟨id, fun y => CompactFold.whole_ball x y r hw, fun _ _ => rfl,
      fun y μ => Bg.PathGeometry.dist_step_le (y, μ), fun _ => le_rfl⟩
  have h4 : 4 * r ≤ R := hr.resolve_right hw
  have h2 : 2 * r < R := by omega
  let f (y : Site R R) : Site R R :=
    (CompactFold.axisRetract x.1 r y.1, CompactFold.axisRetract x.2 r y.2)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro y
    exact CompactFold.ball_of_indices x (f y) r _ _
      (CompactFold.returnIndex_le r _) (CompactFold.returnIndex_le r _) rfl
  · intro y hy
    obtain ⟨h₁, h₂⟩ := CompactFold.proper_ball_index x y r h2 hy
    exact Prod.ext (CompactFold.axisRetract_fix _ _ _ h₁)
      (CompactFold.axisRetract_fix _ _ _ h₂)
  · intro y μ
    fin_cases μ
    · simpa [f, siteDist, step] using CompactFold.axisRetract_step x.1 y.1 r h4 hR
    · simpa [f, siteDist, step] using CompactFold.axisRetract_step x.2 y.2 r h4 hR
  · intro y
    exact Nat.add_le_add (CompactFold.axisRetract_radial x.1 y.1 r h2)
      (CompactFold.axisRetract_radial x.2 y.2 r h2)

end SigmaModel

