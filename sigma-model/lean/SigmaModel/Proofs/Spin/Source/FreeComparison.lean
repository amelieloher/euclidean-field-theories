module

public import SigmaModel.Proofs.Spin.Source.LeadingComparison
public import SigmaModel.Proofs.Spin.Source.MeanAssembly

/-!
# Free Gaussian comparison including the variance
L3493–L3498. The expected first two coefficients match the deterministic
output row up to the scalar Gaussian variance correction.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory

/-- The first two Taylor sums agree to fourth noise order, after the variance
correction, under the row and variance comparison estimates. -/
theorem free_leading_comparison {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {n l : ℕ} {e : Sph n} {σ : ℝ} {p : X → ℝ} {q : Y → ℝ} {L : Tensor n l →L[ℝ] ℝ}
    (J : ScalarChartJet e σ p L) (J' : ScalarChartJet e σ q L)
    (hn : 2 ≤ n) (hl : 1 ≤ l) (hσ : 0 < σ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) (hL : ‖L‖ ≤ 1)
    (K M g κ : ℝ) (hK : 1 ≤ K) (hM : 1 ≤ M) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hA : ‖fderiv ℝ (harmonic l) (e : Amb n)‖ ≤ K)
    (hB : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (harmonic l)) (e : Amb n)‖ ≤ K)
    (u h : X × Fin n → ℝ) (w v : Y × Fin n → ℝ)
    (hu : ‖projectedRowCLM e p u‖ ≤ K * M)
    (hh : ‖projectedRowCLM e p h‖ ≤ K * M)
    (hw : ‖projectedRowCLM e q w‖ ≤ K * M)
    (hv : ‖projectedRowCLM e q v‖ ≤ K * M)
    (huw : ‖projectedRowCLM e p u - projectedRowCLM e q w‖ ≤ g ^ 4)
    (hhv : ‖projectedRowCLM e p h - projectedRowCLM e q v‖ ≤ g ^ 4)
    (C : X → X → ℝ) (hP : (spinCovCoords n C).PosSemidef)
    (hκ : |κ - (∑ x, ∑ y, p x * C x y * p y) * spinEigenvalue n l / 2| ≤ g ^ 2) :
    let μ := gaussianCoords u (spinCovCoords n C)
    let T := fun z => g * spinWickEval (J.scalar 1) z + g ^ 2 * spinWickEval (J.scalar 2) z
    let dT := fun z => g * fderiv ℝ (spinWickEval (J.scalar 1)) z h +
      g ^ 2 * fderiv ℝ (spinWickEval (J.scalar 2)) z h
    let T' := g * spinWickEval (J'.scalar 1) w + g ^ 2 * spinWickEval (J'.scalar 2) w
    let dT' := g * fderiv ℝ (spinWickEval (J'.scalar 1)) w v +
      g ^ 2 * fderiv ℝ (spinWickEval (J'.scalar 2)) w v
    |(∫ z, T z ∂μ) - T' + κ * g ^ 2 * L (harmonic l (e : Amb n))| ≤
      (K + 4 * K ^ 2 + 1) * g ^ 4 * M ^ 4 ∧
    |(∫ z, dT z ∂μ) - dT'| ≤ (K + 4 * K ^ 2 + 1) * g ^ 4 * M ^ 4 := by
  intro μ T dT T' dT'
  have H := scalar_expected_leading J hn hl hσ hp C hP u h
  have H' := scalar_leading_match J J' hn hl hσ hp hq hL K M (g ^ 4) hK hM
    (pow_nonneg hg _) hA hB u h w v hu hh hw hv huw hhv
  let κ₀ := (∑ x, ∑ y, p x * C x y * p y) * spinEigenvalue n l / 2
  let H₀ := L (harmonic l (e : Amb n))
  have hH : |H₀| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans
      (norm_harmonic_le _ _))
  have hI (m : Fin 5) := wickEval_integrable (J.scalar m) (spinCovCoords n C) u
  have hD (m : Fin 5) : Integrable (fun z => fderiv ℝ (spinWickEval (J.scalar m)) z h) μ := by
    simp_rw [taggedEval_deriv]
    exact integrable_finsetSum _ fun j _ => taggedEval_integrable (spinCovCoords n C)
      u h hP (J.scalar m) (fun i => decide (i = j))
  have h1 : ∫ z, T z ∂μ = g * spinWickEval (J.scalar 1) u +
      g ^ 2 * (spinWickEval (J.scalar 2) u - κ₀ * H₀) := by
    unfold T
    rw [integral_add ((hI 1).const_mul _) ((hI 2).const_mul _), integral_const_mul,
      integral_const_mul, H.1, H.2.1]
    rfl
  have h2 : ∫ z, dT z ∂μ = g * fderiv ℝ (spinWickEval (J.scalar 1)) u h +
      g ^ 2 * fderiv ℝ (spinWickEval (J.scalar 2)) u h := by
    unfold dT
    rw [integral_add ((hD 1).const_mul _) ((hD 2).const_mul _), integral_const_mul,
      integral_const_mul, H.2.2.1, H.2.2.2]
  have hvar : |(κ - κ₀) * g ^ 2 * H₀| ≤ g ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hg 2)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (pow_nonneg hg 2))
      (abs_nonneg _)).trans ((mul_le_of_le_one_right (by positivity) hH).trans_eq (by ring))
  have hg4 : 0 ≤ g ^ 4 := by positivity
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hM' : M ≤ M ^ 4 := le_self_pow₀ hM (by decide)
  have hbound (a b : ℝ) (ha : |a| ≤ K * g ^ 4)
      (hb : |b| ≤ 4 * K ^ 2 * M * g ^ 4) :
      |g * a + g ^ 2 * b| ≤ (K + 4 * K ^ 2) * g ^ 4 * M ^ 4 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg (pow_nonneg hg 2)]
    have ha' := (mul_le_of_le_one_left (abs_nonneg a) hg').trans
      (ha.trans (le_mul_of_one_le_right (by positivity) hM4))
    have hb' : g ^ 2 * |b| ≤ 4 * K ^ 2 * M ^ 4 * g ^ 4 :=
      (mul_le_of_le_one_left (abs_nonneg b) (pow_le_one₀ hg hg')).trans
        (hb.trans (by gcongr))
    nlinarith only [ha', hb']
  constructor
  · rw [h1]
    have he : g * spinWickEval (J.scalar 1) u +
        g ^ 2 * (spinWickEval (J.scalar 2) u - κ₀ * H₀) - T' + κ * g ^ 2 * H₀ =
      (g * (spinWickEval (J.scalar 1) u - spinWickEval (J'.scalar 1) w) +
        g ^ 2 * (spinWickEval (J.scalar 2) u - spinWickEval (J'.scalar 2) w)) +
        (κ - κ₀) * g ^ 2 * H₀ := by dsimp only [T']; ring
    change |g * spinWickEval (J.scalar 1) u +
      g ^ 2 * (spinWickEval (J.scalar 2) u - κ₀ * H₀) - T' + κ * g ^ 2 * H₀| ≤ _
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add (hbound _ _ H'.1
      (H'.2.1.trans (by gcongr; norm_num)))
      (hvar.trans (le_mul_of_one_le_right hg4 hM4))).trans_eq (by ring))
  · rw [h2]
    have he : g * fderiv ℝ (spinWickEval (J.scalar 1)) u h +
        g ^ 2 * fderiv ℝ (spinWickEval (J.scalar 2)) u h - dT' =
      g * (fderiv ℝ (spinWickEval (J.scalar 1)) u h -
        fderiv ℝ (spinWickEval (J'.scalar 1)) w v) +
      g ^ 2 * (fderiv ℝ (spinWickEval (J.scalar 2)) u h -
        fderiv ℝ (spinWickEval (J'.scalar 2)) w v) := by dsimp only [dT']; ring
    rw [he]
    exact (hbound _ _ H'.2.2.1 H'.2.2.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (pow_nonneg hg 4)) (pow_nonneg (by linarith) 4))

end SigmaModel.SpinSource
