module

public import SigmaModel.Statements.Bg.Lattice.Poisson
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Summability of lattice Fourier bounds

The lattice sums used in `FourierAnnulus.Stmt` and `PoissonOrderTwo.Stmt`
at L2578 and L3136.
-/

public section

namespace SigmaModel.Bg.PoissonBounds

open Filter Set

theorem radius_nonneg (z : Lattice) : 0 ≤ latticeRadius z := norm_nonneg _

theorem abs_coordinate_le_radius (z : Lattice) (i : Fin 2) :
    |(z i : ℝ)| ≤ latticeRadius z :=
  PiLp.norm_apply_le (WithLp.toLp 2 (fun i => (z i : ℝ)) : Amb 2) i

theorem norm_le_radius (z : Lattice) : ‖z‖ ≤ latticeRadius z :=
  (pi_norm_le_iff_of_nonneg (radius_nonneg z)).2 fun i => by
    simpa only [Int.norm_eq_abs] using abs_coordinate_le_radius z i

private theorem radius_le_twice_max (z : Lattice) :
    latticeRadius z ≤ 2 * max |(z 0 : ℝ)| |(z 1 : ℝ)| := by
  let M := max |(z 0 : ℝ)| |(z 1 : ℝ)|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left ..)
  have h (i : Fin 2) : |(z i : ℝ)| ≤ M := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold latticeRadius
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  change ‖(z 0 : ℝ)‖ ^ 2 + ‖(z 1 : ℝ)‖ ^ 2 ≤ (2 * M) ^ 2
  simp only [Real.norm_eq_abs]
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) (h 0) 2,
    pow_le_pow_left₀ (abs_nonneg _) (h 1) 2, sq_nonneg M]

theorem exists_large_coordinate (z : Lattice) :
    ∃ i : Fin 2, latticeRadius z ≤ 2 * |(z i : ℝ)| := by
  have h := radius_le_twice_max z
  by_cases he : |(z 0 : ℝ)| ≤ |(z 1 : ℝ)|
  · exact ⟨1, (max_eq_right he) ▸ h⟩
  · exact ⟨0, (max_eq_left (le_of_not_ge he)) ▸ h⟩

theorem summable_inverse_norm_pow (n : ℕ) (hn : 3 ≤ n) :
    Summable (fun z : Lattice => (‖z‖ ^ n)⁻¹) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] using
    EisensteinSeries.summable_one_div_norm_rpow hn'

theorem summable_shifted_radius_pow (n : ℕ) (hn : 3 ≤ n)
    {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => ((1 + a * latticeRadius z) ^ n)⁻¹) := by
  classical
  let g (z : Lattice) : ℝ := if z = 0 then 1 else (a ^ n)⁻¹ * (‖z‖ ^ n)⁻¹
  have hg : Summable g := by
    apply ((summable_inverse_norm_pow n hn).mul_left (a ^ n)⁻¹).congr_cofinite
    filter_upwards [eventually_cofinite_ne (0 : Lattice)] with z hz
    simp [g, hz]
  refine hg.of_nonneg_of_le (fun z => by positivity [radius_nonneg z]) ?_
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show g 0 = 1 by simp [g]]
    have h : 1 ≤ 1 + a * latticeRadius 0 :=
      le_add_of_nonneg_right (mul_nonneg ha.le (radius_nonneg _))
    simpa only [inv_one] using inv_anti₀ zero_lt_one (one_le_pow₀ (n := n) h)
  · rw [show g z = ((a * ‖z‖) ^ n)⁻¹ by simp [g, hz, mul_pow, mul_comm]]
    apply inv_anti₀ (by positivity [norm_pos_iff.mpr hz])
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (norm_le_radius z) ha.le]

end SigmaModel.Bg.PoissonBounds
