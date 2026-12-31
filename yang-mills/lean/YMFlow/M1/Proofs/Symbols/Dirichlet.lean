module

public import YMFlow.M1.Defs.Aliases
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import YMFlow.Lib.Torus.Torus01

/-!
# The Dirichlet averages of (e.tj)

`D_ℓ(u) = ℓ⁻¹ Σ_{|n|≤(ℓ-1)/2} e^{inu}` for odd `ℓ`: the shift to the path sum, the product rule
`D_{ℓℓ'}(u) = D_ℓ(ℓ'u) D_{ℓ'}(u)`, and the bounds used in (e.alias) and in the Green function.
-/

@[expose] public section

namespace YMFlow.M1.Symbols

open YMFlow

theorem pathSum_mul_sub (ℓ : ℕ) (u : ℂ) :
    Lib.Torus.pathSum ℓ u * (Complex.exp (Complex.I * u) - 1) = Complex.exp (Complex.I * (ℓ : ℂ) * u) - 1 := by
  unfold Lib.Torus.pathSum
  simp only [mul_assoc, mul_comm Complex.I, Complex.exp_nat_mul]
  exact geom_sum_mul _ _

theorem pathSum_zero (ℓ : ℕ) : Lib.Torus.pathSum ℓ 0 = ℓ := by
  simp [Lib.Torus.pathSum]

theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

theorem norm_dirichletAvg {ℓ : ℕ} (hℓ : Odd ℓ) (u : ℝ) :
    ‖dirichletAvg ℓ (u : ℂ)‖ = (ℓ : ℝ)⁻¹ * ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ := by
  obtain ⟨m, rfl⟩ := hℓ
  rw [Lib.Torus.dirichletAvg_eq_Symbols, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have : ‖Complex.exp (-(Complex.I * (m : ℂ) * (u : ℂ)))‖ = 1 := by
    have h := norm_exp_I_mul_real (-(m * u))
    rw [show -(Complex.I * (m : ℂ) * (u : ℂ)) = Complex.I * ((-(m * u) : ℝ) : ℂ) by push_cast; ring]
    exact h
  rw [this, one_mul]

theorem norm_pathSum_le (ℓ : ℕ) (u : ℝ) : ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ ≤ ℓ := by
  unfold Lib.Torus.pathSum
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ Finset.range ℓ, ‖Complex.exp (Complex.I * (n : ℂ) * (u : ℂ))‖ = 1 := by
    intro n _
    have h := norm_exp_I_mul_real (n * u)
    rw [show Complex.I * (n : ℂ) * (u : ℂ) = Complex.I * (((n : ℝ) * u : ℝ) : ℂ) by push_cast; ring]
    exact h
  rw [Finset.sum_congr rfl this]
  simp

theorem norm_pathSum_sin (ℓ : ℕ) (u : ℝ) :
    ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * |Real.sin (u / 2)| = |Real.sin (ℓ * u / 2)| := by
  have h := congrArg norm (pathSum_mul_sub ℓ (u : ℂ))
  rw [norm_mul] at h
  have h1 := Complex.norm_exp_I_mul_ofReal_sub_one u
  have h2 := Complex.norm_exp_I_mul_ofReal_sub_one ((ℓ : ℝ) * u)
  have e1 : Complex.exp (Complex.I * (u : ℂ)) - 1 = Complex.exp (Complex.I * ((u : ℝ) : ℂ)) - 1 := rfl
  have e2 : Complex.exp (Complex.I * (ℓ : ℂ) * (u : ℂ)) - 1 =
      Complex.exp (Complex.I * (((ℓ : ℝ) * u : ℝ) : ℂ)) - 1 := by
    push_cast
    rw [mul_assoc]
  rw [e2, h2, e1, h1] at h
  simp only [norm_mul, Real.norm_eq_abs] at h
  norm_num at h
  linarith

theorem norm_dirichletAvg_le_one {ℓ : ℕ} (hℓ : Odd ℓ) (u : ℝ) : ‖dirichletAvg ℓ (u : ℂ)‖ ≤ 1 := by
  rw [norm_dirichletAvg hℓ]
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact norm_pathSum_le ℓ u

theorem norm_dirichletAvg_le {ℓ : ℕ} (hℓ : Odd ℓ) {u : ℝ} (hu : |u| ≤ Real.pi) (hu0 : u ≠ 0) :
    ‖dirichletAvg ℓ (u : ℂ)‖ ≤ Real.pi / (ℓ * |u|) := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hu' : 0 < |u| := abs_pos.2 hu0
  have h := norm_pathSum_sin ℓ u
  have hs : 2 / Real.pi * |u / 2| ≤ |Real.sin (u / 2)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
  have h1 : |Real.sin (ℓ * u / 2)| ≤ 1 := Real.abs_sin_le_one _
  rw [norm_dirichletAvg hℓ, le_div_iff₀ (by positivity)]
  rw [abs_div, abs_two] at hs
  have hn : 0 ≤ ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ := norm_nonneg _
  have hπ := Real.pi_pos
  have : ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * (2 / Real.pi * (|u| / 2)) ≤ 1 := by
    calc _ ≤ ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * |Real.sin (u / 2)| := by gcongr
      _ ≤ 1 := h ▸ h1
  have e : (ℓ : ℝ)⁻¹ * ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * (ℓ * |u|) = ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * |u| := by
    field_simp
  rw [e]
  have e2 : ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * (2 / Real.pi * (|u| / 2)) =
      ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * |u| / Real.pi := by field_simp
  rw [e2, div_le_one hπ] at this
  exact this

theorem two_div_pi_le_norm_dirichletAvg {ℓ : ℕ} (hℓ : Odd ℓ) {u : ℝ} (hu : |u| ≤ Real.pi / ℓ) :
    2 / Real.pi ≤ ‖dirichletAvg ℓ (u : ℂ)‖ := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  have hπ := Real.pi_pos
  rcases eq_or_ne u 0 with rfl | hu0
  · obtain ⟨m, rfl⟩ := hℓ
    have : dirichletAvg (2 * m + 1) ((0 : ℝ) : ℂ) = 1 := by
      rw [Lib.Torus.dirichletAvg_eq_Symbols]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, pathSum_zero]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))
    rw [this]
    simp only [norm_one]
    rw [div_le_one hπ]
    linarith [Real.two_le_pi]
  · have hu' : 0 < |u| := abs_pos.2 hu0
    have h := norm_pathSum_sin ℓ u
    have hs : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hs2 : 2 / Real.pi * |(ℓ : ℝ) * u / 2| ≤ |Real.sin (ℓ * u / 2)| :=
      Real.mul_abs_le_abs_sin (by
        rw [abs_div, abs_two, abs_mul, Nat.abs_cast]
        have : (ℓ : ℝ) * |u| ≤ Real.pi := by rwa [le_div_iff₀ hpos, mul_comm] at hu
        linarith)
    rw [abs_div, abs_two, abs_mul, Nat.abs_cast] at hs2
    rw [abs_div, abs_two] at hs
    rw [norm_dirichletAvg hℓ]
    have hn : 0 ≤ ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ := norm_nonneg _
    have key : ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * (|u| / 2) ≥ 2 / Real.pi * ((ℓ : ℝ) * |u| / 2) := by
      calc ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * (|u| / 2) ≥ ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ * |Real.sin (u / 2)| := by gcongr
        _ = |Real.sin (ℓ * u / 2)| := h
        _ ≥ _ := hs2
    have h3 : 2 / Real.pi * (ℓ : ℝ) ≤ ‖Lib.Torus.pathSum ℓ (u : ℂ)‖ := by
      refine le_of_mul_le_mul_right ?_ (show 0 < |u| / 2 by positivity)
      calc 2 / Real.pi * (ℓ : ℝ) * (|u| / 2) = 2 / Real.pi * ((ℓ : ℝ) * |u| / 2) := by ring
        _ ≤ _ := key
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    exact h3

theorem one_sub_le_norm_dirichletAvg {ℓ : ℕ} (hℓ : Odd ℓ) (u : ℝ) :
    1 - (ℓ : ℝ) ^ 2 * u ^ 2 / 8 ≤ ‖dirichletAvg ℓ (u : ℂ)‖ := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
  refine le_trans ?_ (Complex.re_le_norm _)
  obtain ⟨m, hm⟩ := hℓ
  unfold dirichletAvg
  have hm2 : (((ℓ : ℤ) - 1) / 2) = (m : ℤ) := by omega
  rw [hm2]
  have hre : (((ℓ : ℂ)⁻¹ * ∑ n ∈ Finset.Icc (-(m : ℤ)) m, Complex.exp (Complex.I * (n : ℂ) * (u : ℂ)))).re =
      (ℓ : ℝ)⁻¹ * ∑ n ∈ Finset.Icc (-(m : ℤ)) m, Real.cos ((n : ℝ) * u) := by
    have e1 : ((ℓ : ℂ)⁻¹) = (((ℓ : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [e1, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have : Complex.I * (n : ℂ) * (u : ℂ) = (((n : ℝ) * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  have hcard : (Finset.Icc (-(m : ℤ)) m).card = ℓ := by
    rw [Int.card_Icc]; omega
  have hb : ∀ n ∈ Finset.Icc (-(m : ℤ)) m, 1 - (m : ℝ) ^ 2 * u ^ 2 / 2 ≤ Real.cos ((n : ℝ) * u) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (n : ℝ) * u)
    have h2 : (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hn.2
      have : -(m : ℝ) ≤ n := by exact_mod_cast hn.1
      nlinarith
    have h3 : ((n : ℝ) * u) ^ 2 / 2 ≤ (m : ℝ) ^ 2 * u ^ 2 / 2 := by
      rw [mul_pow]
      have := sq_nonneg u
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have hmℓ : (2 * (m : ℝ)) ≤ ℓ := by rw [hm]; push_cast; linarith
  have hℓ' : (ℓ : ℝ)⁻¹ * (ℓ * (1 - (m : ℝ) ^ 2 * u ^ 2 / 2)) = 1 - (m : ℝ) ^ 2 * u ^ 2 / 2 := by
    field_simp
  calc 1 - (ℓ : ℝ) ^ 2 * u ^ 2 / 8 ≤ 1 - (m : ℝ) ^ 2 * u ^ 2 / 2 := by
        have : (m : ℝ) ^ 2 * 4 ≤ (ℓ : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        nlinarith [sq_nonneg u]
    _ = (ℓ : ℝ)⁻¹ * (ℓ * (1 - (m : ℝ) ^ 2 * u ^ 2 / 2)) := hℓ'.symm
    _ ≤ _ := by gcongr

theorem dirichletAvg_zero {ℓ : ℕ} (hℓ : Odd ℓ) : dirichletAvg ℓ 0 = 1 := by
  obtain ⟨m, rfl⟩ := hℓ
  rw [Lib.Torus.dirichletAvg_eq_Symbols]
  simp only [mul_zero, neg_zero, Complex.exp_zero, one_mul, pathSum_zero]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))

end YMFlow.M1.Symbols
