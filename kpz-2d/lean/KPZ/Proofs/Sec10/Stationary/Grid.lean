module

import KPZ.Proofs.Common.HeatAverages
public import KPZ.Defs.Growth
public import KPZ.Defs.Heights
import KPZ.Proofs.Foundations.Convexity.LaplaceLogConvex
import KPZ.Proofs.Foundations.Convexity.SemiconvexCube
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import Mathlib.Algebra.Order.Floor.Ring

/-! Convexity at the vertices of the unit lattice cubes for the once-smoothed
height, as used in Step 2 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace KPZ.StationaryProof

open Foundations.HeightHeat

/-- Grid points with each coordinate in the integer interval ([-N,N]). -/
@[expose] public def stationaryGrid (N : ℕ) (u : Fin 2 → Fin (2 * N + 1)) : Plane :=
  WithLp.toLp 2 fun i => (u i).val - (N : ℝ)

private theorem grid_bound (N : ℕ) (u : Fin 2 → Fin (2 * N + 1)) (i : Fin 2) :
    |stationaryGrid N u i| ≤ N := by
  have hu : (u i).val ≤ 2 * N := Nat.lt_succ_iff.mp (u i).isLt
  have hu' : ((u i).val : ℝ) ≤ 2 * N := by exact_mod_cast hu
  change |((u i).val : ℝ) - N| ≤ N
  exact abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) (u i).val], by linarith⟩

public theorem stationaryGrid_norm {r : ℝ} (hr : 6 / 5 ≤ r)
    (u : Fin 2 → Fin (2 * (⌈r⌉₊ + 1) + 1)) : ‖stationaryGrid (⌈r⌉₊ + 1) u‖ ≤ 4 * r := by
  let N := ⌈r⌉₊ + 1
  have hN : (N : ℝ) ≤ r + 2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hNr : (3 / 2 : ℝ) * N ≤ 4 * r := by linarith
  refine ((sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (3 / 2 : ℝ) * N by positivity)).1 ?_).trans hNr
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h₀ := pow_le_pow_left₀ (abs_nonneg _) (grid_bound N u 0) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (grid_bound N u 1) 2
  rw [sq_abs] at h₀ h₁
  nlinarith only [h₀, h₁, sq_nonneg (N : ℝ)]

private theorem grid_has_point (N : ℕ) (z : Fin 2 → ℤ)
    (hz : ∀ i, -(N : ℤ) ≤ z i ∧ z i ≤ N) :
    ∃ u : Fin 2 → Fin (2 * N + 1), ∀ i, stationaryGrid N u i = (z i : ℝ) := by
  have hval i : (((z i + N).toNat : ℕ) : ℤ) = z i + N :=
    Int.toNat_of_nonneg (by linarith only [(hz i).1])
  have hi i : (z i + N).toNat < 2 * N + 1 := by
    have h : ((((z i + N).toNat : ℕ) : ℤ)) < (2 * N + 1 : ℤ) := by
      rw [hval]
      linarith only [(hz i).2]
    exact_mod_cast h
  refine ⟨fun i => ⟨(z i + N).toNat, hi i⟩, fun i => ?_⟩
  change (((z i + N).toNat : ℕ) : ℝ) - N = _
  have he := congrArg (fun m : ℤ => (m : ℝ)) (hval i)
  push_cast at he
  linarith only [he]

/-- Passing from the grid to the ball costs a factor of three and the
quadratic correction for one unit cube. -/
public theorem stationaryGrid_controls {r : ℝ} (h : Height)
    (hb : ∃ C : ℝ, ∀ x, h x ≤ C) (y : Plane) {M : ℝ} (hM : 0 ≤ M)
    (hgrid : ∀ u, |smoothedHeight 1 h (stationaryGrid (⌈r⌉₊ + 1) u) -
      smoothedHeight 1 h y| ≤ M) :
    ∀ x : Plane, ‖x‖ ≤ r → |smoothedHeight 1 h x - smoothedHeight 1 h y| ≤ 3 * M + 2 := by
  obtain ⟨C, hC⟩ := hb
  intro x hx
  let w := WithLp.ofLp x
  let z : Fin 2 → ℤ := fun i => ⌊w i⌋
  let c : Fin 2 → ℝ := fun i => z i
  let N := ⌈r⌉₊ + 1
  let f : (Fin 2 → ℝ) → ℝ := fun v => smoothedHeight 1 h (WithLp.toLp 2 v) - smoothedHeight 1 h y
  have hconv : ConvexOn ℝ univ fun v => f v + (∑ i, v i ^ 2) / 2 := by
    have hc := ((KPZ.convex_smoothedHeight_add_sq h hC).add_const (-smoothedHeight 1 h
      y)).comp_linearMap
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
    simp only [preimage_univ, Function.comp_def] at hc
    convert hc using 1
    ext v
    change smoothedHeight 1 h (WithLp.toLp 2 v) - smoothedHeight 1 h y + _ =
      smoothedHeight 1 h (WithLp.toLp 2 v) + ‖WithLp.toLp 2 v‖ ^ 2 / 2 - _
    rw [EuclideanSpace.real_norm_sq_eq]
    ring
  have hw (i : Fin 2) : |w i| ≤ r := by
    have he := PiLp.norm_apply_le x i
    exact (by simpa only [Real.norm_eq_abs] using he : |w i| ≤ ‖x‖).trans hx
  have hz (i : Fin 2) : -(⌈r⌉₊ : ℤ) ≤ z i ∧ z i ≤ ⌈r⌉₊ := by
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith only [(abs_le.mp (hw i)).1, Nat.le_ceil r]
    · have h₀ := Int.floor_le (w i)
      have h₁ : (z i : ℝ) ≤ ⌈r⌉₊ := by
        exact h₀.trans ((abs_le.mp (hw i)).2.trans (Nat.le_ceil r))
      exact_mod_cast h₁
  have hwc (i : Fin 2) : |w i - c i| ≤ 1 := by
    exact abs_le.2 ⟨by linarith only [Int.floor_le (w i)], by linarith only [Int.lt_floor_add_one (w i)]⟩
  have hc : |f c| ≤ M := by
    obtain ⟨u, hu⟩ := grid_has_point N z fun i => by
      obtain ⟨ha, hb⟩ := hz i
      dsimp only [N]
      omega
    have he : stationaryGrid N u = WithLp.toLp 2 c := by ext i; exact hu i
    have hh := hgrid u
    rw [he] at hh
    exact hh
  have hvertices (ε : Fin 2 → Bool) : f (fun i => c i + if ε i then 1 else -1) ≤ M := by
    let v : Fin 2 → ℤ := fun i => z i + if ε i then 1 else -1
    obtain ⟨u, hu⟩ := grid_has_point N v fun i => by
      obtain ⟨ha, hb⟩ := hz i
      dsimp only [N, v]
      split <;> omega
    have he : stationaryGrid N u = WithLp.toLp 2 (fun i => c i + if ε i then 1 else -1) := by
      ext i
      rw [hu]
      dsimp only [v, c]
      split <;> push_cast <;> rfl
    have hh := hgrid u
    rw [he] at hh
    exact (le_abs_self _).trans hh
  have hMax : (⨆ ε : Fin 2 → Bool, f (fun i => c i + if ε i then 1 else -1)) ≤ M :=
    ciSup_le hvertices
  obtain ⟨hhi, hlo⟩ := Foundations.semiconvexCube 2 f hconv 1 (by norm_num) c w hwc
  norm_num at hhi hlo
  change |f w| ≤ _
  exact abs_le.2 ⟨by linarith only [hlo, (abs_le.mp hc).1, hMax],
    by linarith only [hhi, hMax, hM]⟩

end KPZ.StationaryProof
