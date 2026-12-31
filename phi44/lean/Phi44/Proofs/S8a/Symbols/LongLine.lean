module

public import Phi44.Proofs.S8a.Symbols.TorusGrid
import Phi44.Proofs.S8a.Symbols.MomentumDerivative
import Phi44.Proofs.Foundations.S7.RefZ4.Integrability
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The finite-volume comparison for the covariance

Paper lines 1716–1718 and 1731. Apply a cell estimate to the massive
Fourier integrand on the centered grid, then compare the two integrals
in the mass parameter.
-/

open Filter MeasureTheory Metric Set

namespace Phi44.Proofs.Symbols

private theorem abs_wave_sub_le (x : Site) (u q : Fin 4 → ℝ) :
    ‖waveCos x u - waveCos x q‖ ≤ (∑ j, |(x j : ℝ)|) * ‖u - q‖ := by
  rw [waveCos, waveCos, Real.norm_eq_abs]
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  calc
    _ ≤ ∑ j : Fin 4, |u j * (x j : ℝ) - q j * (x j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [← sub_mul, abs_mul, mul_comm, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (u - q) j) (abs_nonneg _)

private theorem waveCos_gradient (x : Site) (q : Fin 4 → ℝ) :
    ‖fderiv ℝ (waveCos x) q‖ ≤ ∑ j, |(x j : ℝ)| :=
  norm_fderiv_le_of_lip' ℝ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Eventually.of_forall fun u => abs_wave_sub_le x u q)

private theorem integrand_gradient {S : (Fin 4 → ℝ) → ℝ} (hS : Differentiable ℝ S)
    {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hval : ∀ q ∈ momentumBox, 0 ≤ S q ∧ S q ≤ 144 / (‖q‖ ^ 2 + t))
    (hgrad : ∀ q ∈ momentumBox, ‖fderiv ℝ S q‖ ≤ B * ‖q‖ / (‖q‖ ^ 2 + t) ^ 2)
    {N : ℕ} [NeZero N] (x : TorusSite N) {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq₀ : q ≠ 0) :
    ‖fderiv ℝ (fun u => S u * waveCos (torusLift x) u) q‖ ≤
      ((B + 1152) * (1 + torusDist 0 x)) / ‖q‖ ^ 3 := by
  let r := ‖q‖
  let d := torusDist 0 x
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hr : 0 < r := norm_pos_iff.mpr hq₀
  have hr₄ : r ≤ 4 := (mem_ball_zero_iff.mp (momentumBox_subset_ball hq)).le
  have hw : Differentiable ℝ (waveCos (torusLift x)) := by unfold waveCos; fun_prop
  rw [fderiv_fun_mul (hS q) (hw q)]
  have he : B * r / (r ^ 2 + t) ^ 2 ≤ B / r ^ 3 := by
    calc
      _ ≤ B * r / (r ^ 2) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hB hr.le) (by positivity)
          (pow_le_pow_left₀ (sq_nonneg r) (le_add_of_nonneg_right ht.le) 2)
      _ = _ := by field_simp [hr.ne']
  have hsize : S q ≤ 576 / r ^ 3 := calc
    _ ≤ 144 / (r ^ 2 + t) := (hval q hq).2
    _ ≤ 144 / r ^ 2 := div_le_div_of_nonneg_left
      (by norm_num) (sq_pos_of_pos hr) (le_add_of_nonneg_right ht.le)
    _ = (144 * r) / r ^ 3 := by field_simp [hr.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hr₄]) (pow_nonneg hr.le 3)
  calc
    _ ≤ ‖S q • fderiv ℝ (waveCos (torusLift x)) q‖ +
      ‖waveCos (torusLift x) q • fderiv ℝ S q‖ := norm_add_le _ _
    _ ≤ (576 / r ^ 3) * (2 * d) + 1 * (B / r ^ 3) := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hval q hq).1]
      exact add_le_add
        (mul_le_mul hsize ((waveCos_gradient _ _).trans (torus_lift_bound x))
          (norm_nonneg _) (by positivity))
        (mul_le_mul (waveCos_bound _ _) ((hgrad q hq).trans he) (norm_nonneg _) zero_le_one)
    _ ≤ _ := by
      change 576 / r ^ 3 * (2 * d) + 1 * (B / r ^ 3) ≤ (B + 1152) * (1 + d) / r ^ 3
      rw [one_mul, div_mul_eq_mul_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le 3)
      nlinarith only [mul_nonneg hB hd]

private noncomputable def normalizer : ℝ := (2 * Real.pi)⁻¹ ^ 4

private theorem normalizer_nonneg : 0 ≤ normalizer := by unfold normalizer; positivity [Real.pi_pos]

private theorem normalizer_le_one : normalizer ≤ 1 := by
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  unfold normalizer
  exact pow_le_one₀ (inv_nonneg.mpr (by positivity [Real.pi_pos])) (inv_le_one_of_one_le₀ hπ)

private theorem normalize_grid {N : ℕ} [NeZero N] :
    normalizer * (2 * Real.pi / (N : ℝ)) ^ 4 = ((N : ℝ) ^ 4)⁻¹ := by
  unfold normalizer
  rw [← mul_pow, ← mul_div_assoc, inv_mul_cancel₀ (by positivity [Real.pi_pos]), one_div, inv_pow]

/-- Quantitative comparison in paper equation e.longline. -/
public theorem longline (ha : GaussianReference.alias.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b → ∀ m : ℕ,
    ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ (N : ℕ) [NeZero N], Even N →
    ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : TorusSite N,
      |refCov b m N ν t 0 x - refCovZ4 b m ν (torusLift x)| ≤
        C * (1 + torusDist 0 x) * (1 / N + t * Real.log (2 / t) + 1 / (t * (N : ℝ) ^ 4)) := by
  obtain ⟨B, hB, hgrad⟩ := covariance_gradient
  let A : ℝ := 8 * (B + 1152) * (2 * Real.pi) * singularIntegral
  let D : ℝ := 8 * radialConstant * 144 * (2 * Real.pi) ^ 4
  let M : ℝ := 3456 * radialConstant
  have hA : 0 ≤ A := by dsimp [A]; positivity [Real.pi_pos, singularIntegral_nonneg]
  have hD : 0 ≤ D := by dsimp [D]; positivity [radialConstant_nonneg]
  have hM : 0 ≤ M := by dsimp [M]; positivity [radialConstant_nonneg]
  let C := 1 + A + D + M
  refine ⟨C, by dsimp [C]; linarith only [hA, hD, hM], ?_⟩
  intro b _ hb ho m ν hν N _ hN t ht x
  let d := torusDist 0 x
  let F (u : Fin 4 → ℝ) := refSymbol b m ν t u * waveCos (torusLift x) u
  let h := 2 * Real.pi / (N : ℝ)
  let J := ∫ u in momentumBox, F u
  let J₀ := ∫ u in momentumBox, refSymbol b m ν 0 u * waveCos (torusLift x) u
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hν' : 0 ≤ ν := by linarith only [hν.1]
  obtain ⟨hS, hder⟩ := hgrad b hb ho m ν hν t ht
  have hw : Differentiable ℝ (waveCos (torusLift x)) := by unfold waveCos; fun_prop
  have hval (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) :
      0 ≤ refSymbol b m ν t q ∧ refSymbol b m ν t q ≤ 144 / (‖q‖ ^ 2 + t) :=
    ⟨referenceChain_refSymbol_nonneg m hν' ht.1.le q,
      (covariance_le m hb ho hν ⟨ht.1.le, ht.2⟩ hq (Or.inl ht.1)).trans
        (div_le_div_of_nonneg_left (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1)
          (add_le_add (norm_sq_le_sum_sq q) le_rfl))⟩
  have hsize (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) : ‖F q‖ ≤ 144 / t := by
    rw [show F q = _ from rfl, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hval q hq).1]
    exact ((mul_le_of_le_one_right (hval q hq).1 (waveCos_bound _ _)).trans (hval q hq).2).trans
      (div_le_div_of_nonneg_left (by norm_num) ht.1 (le_add_of_nonneg_left (sq_nonneg _)))
  have hquad := centered_quadrature (F := F) (hS.mul hw) (show 0 ≤ 144 / t by positivity [ht.1])
    (show 0 ≤ (B + 1152) * (1 + d) by positivity)
    hsize (fun q hq hq₀ => integrand_gradient hS ht.1 hB.le hval hder x hq hq₀) (NeZero.pos N)
  have hgrid : refCov b m N ν t 0 x = normalizer * (h ^ 4 * ∑ j : Fin 4 → Fin N, F (centeredCorner j)) := by
    rw [← mul_assoc, normalize_grid, centered_entry ha hb ho hN m hν ht.1 x]
  have hgrid_error : |refCov b m N ν t 0 x - normalizer * J| ≤
      A * (1 + d) * (1 / N) + D * (1 / (t * (N : ℝ) ^ 4)) := by
    rw [hgrid, ← mul_sub, abs_mul, abs_of_nonneg normalizer_nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) normalizer_le_one).trans (hquad.trans_eq ?_)
    dsimp only [h, A, D]
    rw [div_pow]
    ring
  have hmass_error : |normalizer * J - refCovZ4 b m ν (torusLift x)| ≤ M * (t * Real.log (2 / t)) := by
    change |normalizer * J - normalizer * J₀| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg normalizer_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) normalizer_le_one).trans
      (covariance_integral_mass_difference m hb ho hν ht (torusLift x))
  have hlog : 0 ≤ t * Real.log (2 / t) :=
    mul_nonneg ht.1.le (Real.log_nonneg ((le_div_iff₀ ht.1).mpr (by linarith only [ht.2])))
  have hd1 : 1 ≤ 1 + d := by linarith only [hd]
  have hC_A : A ≤ C := by dsimp [C]; linarith only [hD, hM]
  have hC_D : D ≤ C := by dsimp [C]; linarith only [hA, hM]
  have hC_M : M ≤ C := by dsimp [C]; linarith only [hA, hD]
  have hfactor_D : D ≤ C * (1 + d) := hC_D.trans (le_mul_of_one_le_right (hD.trans hC_D) hd1)
  have hfactor_M : M ≤ C * (1 + d) := hC_M.trans (le_mul_of_one_le_right (hM.trans hC_M) hd1)
  calc
    _ ≤ |refCov b m N ν t 0 x - normalizer * J| +
        |normalizer * J - refCovZ4 b m ν (torusLift x)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hgrid_error hmass_error
    _ ≤ _ := by
      change _ ≤ C * (1 + d) * _
      rw [mul_add (C * (1 + d)), mul_add (C * (1 + d)), add_right_comm]
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_A (by linarith only [hd] : 0 ≤ 1 + d)) (by positivity))
          (mul_le_mul_of_nonneg_right hfactor_M hlog))
        (mul_le_mul_of_nonneg_right hfactor_D (by positivity [ht.1]))

end Phi44.Proofs.Symbols
