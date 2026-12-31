module

public import Phi44.Statements.S1314.Columns
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Fluctuation of the corrector against one profile

The second term of Step 4 uses Lemma 14.3(ii) with the square of the
lifted test. Summing this bound with the squared spatial profile gives
the diagonal contribution to (e.dual), lines 5280–5283.
-/

open Filter MeasureTheory
open scoped ENNReal Topology ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem gradient_sq_of_sq {L : ℕ} [NeZero L]
    {θ : TorusField L → ℝ} (hd : Differentiable ℝ θ) {a a' : ℝ} (_ha : 0 ≤ a)
    (hval : ∀ φ, |θ φ| ≤ a) (hgrad : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2)
    (φ : TorusField L) :
    ∑ x, partialAt (fun ψ => θ ψ ^ 2) x φ ^ 2 ≤ (2 * a * a') ^ 2 := by
  have he (x : TorusSite L) :
      partialAt (fun ψ => θ ψ ^ 2) x φ = 2 * θ φ * partialAt θ x φ := by
    unfold partialAt
    rw [((hd φ).hasFDerivAt.pow 2).fderiv]
    simp
  simp_rw [he, mul_pow]
  rw [← Finset.mul_sum]
  have hθ : θ φ ^ 2 ≤ a ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hval φ) 2
  calc
    _ ≤ 2 ^ 2 * θ φ ^ 2 * a' ^ 2 :=
      mul_le_mul_of_nonneg_left (hgrad φ) (by positivity)
    _ ≤ 2 ^ 2 * a ^ 2 * a' ^ 2 := by gcongr
    _ = _ := by ring

/-- Turn the one-site decorrelation estimate into the estimate of the
pairing against a profile; the centering is allowed to be sitewise. -/
private theorem profile_pairing {L : ℕ} [NeZero L]
    (μ : Measure (TorusField L)) [IsProbabilityMeasure μ]
    (N : TorusField L → TorusSite L → ℂ) (hN : ∀ x, MemLp (fun φ => N φ x) 2 μ)
    (θ : TorusField L → ℝ) (hm : Measurable θ) (a : ℝ) (hθ : ∀ φ, |θ φ| ≤ a)
    (h : TorusSite L → ℝ) (d : ℝ)
    (hFluct : ∀ x, ‖∫ φ, (N φ x - ∫ ψ, N ψ x ∂μ) * ((θ φ ^ 2 : ℝ) : ℂ) ∂μ‖ ≤ d) :
    let V : TorusField L → TorusSite L → ℂ := fun φ x => (θ φ * h x : ℝ)
    ‖l2InnerField μ V (fun φ x => (N φ x - ∫ ψ, N ψ x ∂μ) * V φ x)‖ ≤
      d * normSqSites h := by
  dsimp only
  unfold l2InnerField
  let f (x : TorusSite L) (φ : TorusField L) :=
    (N φ x - ∫ ψ, N ψ x ∂μ) * ((θ φ ^ 2 : ℝ) : ℂ)
  have he (φ : TorusField L) (x : TorusSite L) :
      conj (↑(θ φ * h x) : ℂ) * ((N φ x - ∫ ψ, N ψ x ∂μ) * ↑(θ φ * h x)) =
        ((h x ^ 2 : ℝ) : ℂ) * f x φ := by
    rw [Complex.conj_ofReal]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hi (x : TorusSite L) : Integrable (f x) μ := by
    have hN' := ((hN x).sub (memLp_const (∫ ψ, N ψ x ∂μ))).integrable (by norm_num)
    have hmul : AEStronglyMeasurable (fun φ => ((θ φ ^ 2 : ℝ) : ℂ)) μ :=
      (hm.pow_const 2).complex_ofReal.aestronglyMeasurable
    apply Integrable.mono' (hN'.norm.const_mul (a ^ 2)) (hN'.aestronglyMeasurable.mul hmul)
    exact ae_of_all _ fun φ => by
      change ‖(N φ x - ∫ ψ, N ψ x ∂μ) * ((θ φ ^ 2 : ℝ) : ℂ)‖ ≤
        a ^ 2 * ‖N φ x - ∫ ψ, N ψ x ∂μ‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm (a ^ 2)]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hθ φ) 2) (norm_nonneg _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => (hi x).const_mul _)]
  simp_rw [integral_const_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold normSqSites
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_comm d]
  exact mul_le_mul_of_nonneg_left (hFluct x) (sq_nonneg _)

/-- The corrector fluctuation term for a single localized test profile. -/
public theorem corrector_profile_fluctuation (hField : CorrectorRandomField.Stmt) :
    TunedSetup.Eventually fun D => ∀ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ [IsProbabilityMeasure (T.gibbs M)],
      ∀ (n j : ℕ), n ≤ j → j ≤ M →
      ∀ (N : TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (GN : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsCorrector (T.gibbs M) (T.lam M) g (D.ell n) N GN →
      ∀ (θ : TorusField (D.side M) → ℝ) (a a' : ℝ), 0 ≤ a → 0 ≤ a' → Differentiable ℝ θ →
        (∀ φ, |θ φ| ≤ a) → (∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2) →
      ∀ h : TorusSite (D.side M) → ℝ,
      let μ := T.gibbs M
      let V : TorusField (D.side M) → TorusSite (D.side M) → ℂ := fun φ x => (θ φ * h x : ℝ)
      ‖l2InnerField μ V (fun φ x => (N φ x - ∫ ψ, N ψ x ∂μ) * V φ x)‖ ≤
        C * (a ^ 2 + D.ell j * (2 * a * a')) *
          (D.b : ℝ) ^ (-(2 * D.kap * ((j : ℝ) - n))) * normSqSites h := by
  unfold TunedSetup.Eventually at *
  filter_upwards [hField] with κ hκ
  filter_upwards [hκ] with b hb
  intro hb₀ hb'
  filter_upwards [hb hb₀ hb'] with θ hθ
  intro Q hQ hr
  filter_upwards [hθ Q hQ hr] with Cbar hCbar
  filter_upwards [hCbar] with K' hK'
  intro c hc
  obtain ⟨C, hC, h⟩ := hK' c hc
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with g hg
  intro T M hM _ n j hnj hj N GN hN Θ a a' ha ha' hd hval hgrad h
  apply profile_pairing _ N (fun x => (hN.2.2.1 x).1.1) Θ hd.continuous.measurable a hval h
  intro x
  exact (hg T M hM).2 n j hnj hj x N GN hN (fun φ => Θ φ ^ 2) (a ^ 2) (2 * a * a')
    (hd.pow 2) (fun φ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hval φ) 2)
    (gradient_sq_of_sq hd ha hval hgrad) (by positivity)

end Phi44.Proofs.TwoGrad
