module

public import SigmaModel.Proofs.Loc.LogDetCorrection.Integrability
public import SigmaModel.Proofs.Loc.LogDetCorrection.PeriodicLog
public import SigmaModel.Proofs.Bg.Lattice.Poisson.PoissonOrderTwo
public import SigmaModel.Statements.Loc.Determinant

/-! `LocLogDetCorrection.Stmt`, the order-two Poisson correction to the Laplacian (L3134-L3136). -/

public section

namespace SigmaModel

open MeasureTheory Set LocLogDetCorrectionAnalysis
open scoped Pointwise

private theorem momentumCube_rescale :
    (2 * Real.pi) • Bg.unitMomentumCube =
      Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hπ.ne', Bg.unitMomentumCube, mem_Icc, mem_Icc]
  simp only [Pi.le_def, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hπ, div_le_iff₀ hπ]
  simp only [show (-1 / 2 : ℝ) * (2 * Real.pi) = -Real.pi by ring,
    show (1 / 2 : ℝ) * (2 * Real.pi) = Real.pi by ring]

private theorem logCorrection_planeCoeff {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ) :
    Bg.planeCoeff (logCorrection κ) 0 =
      ((locAverageLog κ - locAverageLog laplaceForm : ℝ) : ℂ) := by
  obtain ⟨G, hlap⟩ := LaplaceForm.proof.1
  have hπ : 0 < 2 * Real.pi := by positivity
  unfold Bg.planeCoeff
  simp only [Bg.latticeWave, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    Complex.exp_zero, mul_one]
  change (∫ u in Bg.unitMomentumCube, logCorrection κ ((2 * Real.pi) • u)) = _
  rw [Measure.setIntegral_comp_smul_of_pos _ _ _ hπ, momentumCube_rescale]
  simp only [Module.finrank_pi, Fintype.card_fin, logCorrection,
    integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_sub (formLog_integrable hκ) (formLog_integrable hlap)]
  congr 1
  unfold locAverageLog
  ring

private theorem logCorrection_torusSum {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (t w : ℕ) [NeZero t] [NeZero w] :
    ∑ k : Site t w, logCorrection κ (Bg.torusMomentum k) =
      ((locReducedLog κ t w - locReducedLog laplaceForm t w : ℝ) : ℂ) := by
  classical
  have h₀ : Bg.torusMomentum (0 : Site t w) = 0 := by
    funext i
    fin_cases i <;> simp [Bg.torusMomentum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Site t w)), h₀,
    logCorrection_zero hκ, add_zero]
  simp only [logCorrection, locReducedLog, ← Complex.ofReal_sum, Finset.sum_sub_distrib]

theorem LocLogDetCorrection.proof : LocLogDetCorrection.Stmt := by
  intro F r₀ r₁ hr₀ hr₁
  have hr₁' := hr₀.trans_le hr₁
  obtain ⟨B, hB, horder⟩ := logCorrection_orderTwo F
  obtain ⟨C, hC, hpoisson⟩ := Bg.PoissonOrderTwo.proof B r₀ hB hr₀
  refine ⟨r₁ * C, mul_pos hr₁' hC, fun κ hκ => ⟨formLog_integrable hκ, ?_⟩⟩
  intro t w _ _ _ _ hasp
  have ht : 0 < (t : ℝ) := by exact_mod_cast NeZero.pos t
  have hw : 0 < (w : ℝ) := by exact_mod_cast NeZero.pos w
  have hlow : r₀ * (w : ℝ) ≤ t := (le_div_iff₀ hw).mp hasp.1
  have herr := (hpoisson (logCorrection κ) (logCorrection_continuous hκ) (logCorrection_zero hκ)
    (logCorrection_periodic hκ) (logCorrection_smooth_off_lattice hκ) (horder κ hκ)).2.2 t w hlow
  let a : ℝ := (t : ℝ) * w
  let x := locReducedLog κ t w - locReducedLog laplaceForm t w
  let y := locAverageLog κ - locAverageLog laplaceForm
  have ha : 0 < a := mul_pos ht hw
  rw [logCorrection_torusSum hκ, logCorrection_planeCoeff hκ] at herr
  have herr' : |a⁻¹ * x - y| ≤ C / (w : ℝ) ^ 4 := by
    rw [← Complex.ofReal_natCast t, ← Complex.ofReal_natCast w, ← Complex.ofReal_mul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at herr
    exact herr
  change |x - a * y| ≤ _
  calc
    _ = |a * (a⁻¹ * x - y)| := by
      congr 1
      calc
        x - a * y = (a * a⁻¹) * x - a * y := by rw [mul_inv_cancel₀ ha.ne', one_mul]
        _ = _ := by ring
    _ = a * |a⁻¹ * x - y| := by rw [abs_mul, abs_of_pos ha]
    _ ≤ a * (C / (w : ℝ) ^ 4) := mul_le_mul_of_nonneg_left herr' ha.le
    _ = ((t : ℝ) / w) * (C / (w : ℝ) ^ 2) := by dsimp [a]; field_simp
    _ ≤ r₁ * (C / (w : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hasp.2 (by positivity)
    _ = _ := by ring

end SigmaModel
