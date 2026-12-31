module

public import SigmaModel.Statements.Obs.Loads

/-!
# SmallLayerProjection (L1055–L1061, L1995–L2002, L6652–L6654)

In rotated
coordinates the rounding error and the block remainder fit in one layer.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem mat_apply (g : StepGrid) (Y : Lattice) :
    (g.mat *ᵥ Y) 0 = g.re * Y 0 - g.im * Y 1 ∧
      (g.mat *ᵥ Y) 1 = g.im * Y 0 + g.re * Y 1 := by
  constructor <;> simp [StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private theorem slope_remainder {g : StepGrid} (hg : g.IsLawful) (x : Lattice) (μ : Fin 2) :
    |(g.slope x μ : ℝ) - 2 * (g.side : ℝ) ^ 2 * g.index x μ| ≤ (g.side : ℝ) ^ 2 := by
  have hs : (0 : ℤ) < 2 * (g.side : ℤ) ^ 2 := by have := hg.side_pos; positivity
  have h1 := Int.emod_nonneg (g.slope x μ + (g.side : ℤ) ^ 2) hs.ne'
  have h2 := Int.emod_lt_of_pos (g.slope x μ + (g.side : ℤ) ^ 2) hs
  have h3 := Int.mul_ediv_add_emod (g.slope x μ + (g.side : ℤ) ^ 2) (2 * (g.side : ℤ) ^ 2)
  have h4 : g.index x μ = (g.slope x μ + (g.side : ℤ) ^ 2) / (2 * (g.side : ℤ) ^ 2) := rfl
  rw [← h4] at h3
  have h5 : |g.slope x μ - 2 * (g.side : ℤ) ^ 2 * g.index x μ| ≤ (g.side : ℤ) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  exact_mod_cast h5
theorem SmallLayerProjection.proof : SmallLayerProjection.Stmt := by
  intro g P c w hg hℓ h
  have hnorm : (g.re : ℝ) ^ 2 + (g.im : ℝ) ^ 2 = (g.side : ℝ) ^ 2 := by
    exact_mod_cast hg.norm_sq
  have hℓ2 : (2 : ℝ) ≤ (g.side : ℝ) := by exact_mod_cast hℓ
  set ℓ : ℝ := (g.side : ℝ) with hℓdef
  let r : Lattice := fun μ => g.twiceCentre μ / 2
  refine ⟨g.mat *ᵥ c + r, fun x hx => ?_⟩
  let z : Lattice := fun μ => if 0 ≤ g.index x μ - c μ then 1 else -1
  have hz := h x hx z fun μ => by simp only [z]; split_ifs <;> simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ ℓ))
  suffices hh : euclNorm (x - (g.mat *ᵥ c + r)) ≤ ℓ * euclNorm (g.index x + z - c) by linarith
  have hd : ∀ μ, ∃ d : ℝ, (d = 0 ∨ d = 1) ∧ (g.twiceCentre μ : ℝ) = 2 * r μ + d := by
    intro μ
    rcases Int.emod_two_eq_zero_or_one (g.twiceCentre μ) with e | e
    · refine ⟨0, Or.inl rfl, ?_⟩
      have : g.twiceCentre μ = 2 * r μ + 0 := by simp only [r]; omega
      exact_mod_cast this
    · refine ⟨1, Or.inr rfl, ?_⟩
      have : g.twiceCentre μ = 2 * r μ + 1 := by simp only [r]; omega
      exact_mod_cast this
  obtain ⟨d0, hd0, e0⟩ := hd 0
  obtain ⟨d1, hd1, e1⟩ := hd 1
  have q0 : d0 ^ 2 ≤ 1 := by rcases hd0 with rfl | rfl <;> norm_num
  have q1 : d1 ^ 2 ≤ 1 := by rcases hd1 with rfl | rfl <;> norm_num
  have hz' : ∀ μ,
      |(g.index x μ : ℝ) - c μ| + 1 = |((g.index x + z - c) μ : ℝ)| := by
    intro μ
    have : |g.index x μ - c μ| + 1 = |(g.index x + z - c) μ| := by
      simp only [z, Pi.add_apply, Pi.sub_apply]
      split_ifs with h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; ring
    exact_mod_cast this
  have hz0 := hz' 0
  have hz1 := hz' 1
  have r0 := slope_remainder hg x 0
  have r1 := slope_remainder hg x 1
  rw [← hℓdef] at r0 r1
  obtain ⟨s0, s1⟩ := StepGrid.slope_apply g x
  obtain ⟨m0, m1⟩ := mat_apply g c
  have c0 : g.twiceCentre 0 = g.offset 0 - g.offset 1 := rfl
  have c1 : g.twiceCentre 1 = g.offset 0 + g.offset 1 := rfl
  rw [← c0, ← c1] at s0 s1
  have S0 : (g.slope x 0 : ℝ) = g.re * (2 * x 0 - g.twiceCentre 0) +
      g.im * (2 * x 1 - g.twiceCentre 1) := by exact_mod_cast s0
  have S1 : (g.slope x 1 : ℝ) = -g.im * (2 * x 0 - g.twiceCentre 0) +
      g.re * (2 * x 1 - g.twiceCentre 1) := by exact_mod_cast s1
  unfold euclNorm
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ℓ), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  simp only [Pi.sub_apply, Pi.add_apply, m0, m1] at hz0 hz1 ⊢
  push_cast at hz0 hz1 ⊢
  -- names for the numbers
  generalize (g.re : ℝ) = a at *
  generalize (g.im : ℝ) = b at *
  generalize (g.index x 0 : ℝ) = Y0 at *
  generalize (g.index x 1 : ℝ) = Y1 at *
  generalize (c 0 : ℝ) = C0 at *
  generalize (c 1 : ℝ) = C1 at *
  generalize (x 0 : ℝ) = X0 at *
  generalize (x 1 : ℝ) = X1 at *
  generalize (z 0 : ℝ) = Z0 at *
  generalize (z 1 : ℝ) = Z1 at *
  generalize (r 0 : ℝ) = R0 at *
  generalize (r 1 : ℝ) = R1 at *
  rw [S0, e0, e1] at r0
  rw [S1, e0, e1] at r1
  have hL : 2 * ℓ ^ 2 ≤ (ℓ ^ 2) ^ 2 := by
    have h4 : 2 ≤ ℓ ^ 2 := by nlinarith
    rw [pow_two (ℓ ^ 2)]
    exact mul_le_mul_of_nonneg_right h4 (sq_nonneg ℓ)
  have g0 : |a * d0 + b * d1| ≤ ℓ ^ 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a * d1 - b * d0), mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr q0),
      mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr q1)]
  have g1 : |-b * d0 + a * d1| ≤ ℓ ^ 2 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a * d0 + b * d1), mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr q0),
      mul_nonneg (sq_nonneg ℓ) (sub_nonneg.mpr q1)]
  set p0 := X0 - (a * C0 - b * C1 + R0) with hp0
  set p1 := X1 - (b * C0 + a * C1 + R1) with hp1
  have k0 : |a * p0 + b * p1| ≤ ℓ ^ 2 * |Y0 + Z0 - C0| := by
    have e : 2 * (a * p0 + b * p1) =
        (a * (2 * X0 - (2 * R0 + d0)) + b * (2 * X1 - (2 * R1 + d1)) -
        2 * ℓ ^ 2 * Y0) + (a * d0 + b * d1) + 2 * ℓ ^ 2 * (Y0 - C0) := by
      rw [hp0, hp1, ← hnorm]; ring
    have h1 : |2 * (a * p0 + b * p1)| ≤ ℓ ^ 2 + ℓ ^ 2 + 2 * ℓ ^ 2 * |Y0 - C0| := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add r0 g0)) ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ℓ ^ 2)]
    rw [abs_mul, abs_two] at h1
    rw [← hz0]; linarith
  have k1 : |-b * p0 + a * p1| ≤ ℓ ^ 2 * |Y1 + Z1 - C1| := by
    have e : 2 * (-b * p0 + a * p1) =
        (-b * (2 * X0 - (2 * R0 + d0)) + a * (2 * X1 - (2 * R1 + d1)) -
        2 * ℓ ^ 2 * Y1) + (-b * d0 + a * d1) + 2 * ℓ ^ 2 * (Y1 - C1) := by
      rw [hp0, hp1, ← hnorm]; ring
    have h1 : |2 * (-b * p0 + a * p1)| ≤ ℓ ^ 2 + ℓ ^ 2 + 2 * ℓ ^ 2 * |Y1 - C1| := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add r1 g1)) ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ℓ ^ 2)]
    rw [abs_mul, abs_two] at h1
    rw [← hz1]; linarith
  have j0 : (a * p0 + b * p1) ^ 2 ≤ (ℓ ^ 2 * |Y0 + Z0 - C0|) ^ 2 :=
    sq_le_sq.mpr (k0.trans (le_abs_self _))
  have j1 : (-b * p0 + a * p1) ^ 2 ≤ (ℓ ^ 2 * |Y1 + Z1 - C1|) ^ 2 :=
    sq_le_sq.mpr (k1.trans (le_abs_self _))
  rw [mul_pow, sq_abs] at j0 j1
  have hpos : (0 : ℝ) < ℓ ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc ℓ ^ 2 * (p0 ^ 2 + p1 ^ 2) = (a * p0 + b * p1) ^ 2 + (-b * p0 + a * p1) ^ 2 := by
        rw [← hnorm]; ring
    _ ≤ (ℓ ^ 2) ^ 2 * (Y0 + Z0 - C0) ^ 2 + (ℓ ^ 2) ^ 2 * (Y1 + Z1 - C1) ^ 2
      := add_le_add j0 j1
    _ = _ := by ring

end SigmaModel
