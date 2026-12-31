module

public import Phi44Eps.Proofs.S1112.Point.Disc
public import Phi44Eps.Proofs.S1112.Point.Frame
public import Phi44Eps.Proofs.S1112.Covariance.Riesz
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The kernel `𝒢` on the lines `y + ℝvᵢ`

Paper `paper/phi44eps.tex`, lines 4197–4201. "The function `t ↦ 𝒢(y + tσvᵢ)` is holomorphic and bounded for `|t| < 10`, since the real part of the square of the vector `y + tσvᵢ` is at least `1/2`": here for
`|y| ≥ 9/10` (`exists_riesz_disc`).
-/

public section

namespace Phi44Eps.Proofs.PointRate

/-- `κ ≤ C` with an absolute constant, for `𝒢(x) = κ|x|^{α-3}`. -/
theorem exists_rieszConst_le : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), 0 ≤ LimitCov.rieszConst ε ∧ LimitCov.rieszConst ε ≤ C := by
  obtain ⟨m, hm, M, hM, H⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨M / m, by positivity, fun ε hε => ?_⟩
  have h0 := hε.1
  have h1 := hε.2
  obtain ⟨a1, a2⟩ := H ((3 - alphaExp ε) / 2) (by unfold alphaExp; constructor <;> linarith)
  obtain ⟨b1, -⟩ := H (alphaExp ε / 2) (by unfold alphaExp; constructor <;> linarith)
  have c1 : 1 ≤ (2 : ℝ) ^ alphaExp ε := Real.one_le_rpow one_le_two (by unfold alphaExp; linarith)
  have c2 : 1 ≤ Real.pi ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num)
  have c3 : m ≤ 2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2) :=
    b1.trans (le_mul_of_one_le_left (hm.le.trans b1) (one_le_mul_of_one_le_of_one_le c1 c2))
  exact ⟨div_nonneg (hm.le.trans a1) (hm.le.trans c3), div_le_div₀ hM.le a2 hm c3⟩

theorem norm_dir_le (i : Fin 3) : ‖siteToSpace (dir i)‖ ^ 2 ≤ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  match i with
  | 0 => norm_num [siteToSpace, dir]
  | 1 => norm_num [siteToSpace, dir]
  | 2 => norm_num [siteToSpace, dir]

theorem exists_riesz_disc : ∃ M : ℝ, 0 < M ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ u : Space, 9 / 10 ≤ ‖u‖ → ∀ i, ∃ F : ℂ → ℂ, IsDisc M F ∧
    ∀ t : ℝ, |t| < 1 / 20 → (F t).re = rieszKernel ε (u + t • siteToSpace (dir i)) := by
  obtain ⟨C, hC, hκ⟩ := exists_rieszConst_le
  refine ⟨C * 2, by positivity, fun ε hε u hu i => ?_⟩
  obtain ⟨κ0, κ1⟩ := hκ ε hε
  set v := siteToSpace (dir i) with hv
  have hv2 : ‖v‖ ^ 2 ≤ 2 := norm_dir_le i
  set b : ℝ := inner ℝ u v with hb
  let p : ℝ := (alphaExp ε - 3) / 2
  have hp0 : p ≤ 0 := by simp only [p, alphaExp]; linarith [hε.2]
  have hp1 : -1 ≤ p := by simp only [p, alphaExp]; linarith [hε.1]
  have hb2 : |b| ≤ 3 / 2 * ‖u‖ := by
    have h1 : ‖v‖ ≤ 3 / 2 := by nlinarith [norm_nonneg v]
    calc |b| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ ≤ ‖u‖ * (3 / 2) := by gcongr
      _ = _ := mul_comm _ _
  let P : ℂ → ℂ := fun z => (‖u‖ ^ 2 : ℝ) + 2 * (b : ℂ) * z + (‖v‖ ^ 2 : ℝ) * z ^ 2
  have hPre {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (1 / 20)) : 1 / 2 ≤ (P z).re := by
    rw [mem_ball_zero_iff] at hz
    have h1 : ‖2 * (b : ℂ) * z‖ ≤ 2 * (3 / 2 * ‖u‖) * (1 / 20) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_two]
      gcongr
    have h2 : ‖((‖v‖ ^ 2 : ℝ) : ℂ) * z ^ 2‖ ≤ 2 * (1 / 20) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
    have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h1)).1
    have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h2)).1
    simp only [P, Complex.add_re, Complex.ofReal_re]
    nlinarith
  have hPt (t : ℝ) : P t = ((‖u + t • v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ‖u + t • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * b * t + ‖v‖ ^ 2 * t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [h1]
    simp only [P]
    push_cast
    ring
  refine ⟨fun z => (LimitCov.rieszConst ε : ℂ) * P z ^ (p : ℂ), ⟨?_, fun z hz => ?_⟩, fun t ht => ?_⟩
  · intro z hz
    have hd : DifferentiableAt ℂ P z := by
      simp only [P]
      fun_prop
    exact ((hd.cpow_const (Or.inl (by linarith [hPre hz]))).const_mul _).differentiableWithinAt
  · have h1 : 1 / 2 ≤ ‖P z‖ := (hPre hz).trans (Complex.re_le_norm _)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg κ0, Complex.norm_cpow_real]
    have h2 : ‖P z‖ ^ p ≤ 2 := by
      calc ‖P z‖ ^ p ≤ (1 / 2 : ℝ) ^ p := Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hp0
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp1
        _ = 2 := by rw [Real.rpow_neg_one]; norm_num
    gcongr
  · change ((LimitCov.rieszConst ε : ℂ) * P t ^ (p : ℂ)).re = _
    rw [hPt, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, Complex.ofReal_re, LimitCov.rieszKernel_eq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    simp only [p]
    push_cast
    ring

end Phi44Eps.Proofs.PointRate
