module

public import Phi44.Statements.S12.TestedEquation
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.TwoGrad.BochnerBound
import Phi44.Proofs.S1314.TwoGrad.LinkFamily
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform weak Hessian estimate for the test resolvent

The bounds of Lemma 12.8 and the Bochner identity give the first
estimate of Step 2, at line 5258.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology ComplexConjugate

namespace Phi44.Proofs.TwoGrad

private theorem tested_hessian_integrable {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {H : TorusField N → ℝ} (hH : ContDiff ℝ ∞ H) {B : ℝ}
    (hK : ∀ φ x y, |hessian H φ x y| ≤ B) (v : TorusField N → TorusSite N → ℂ)
    (hv : ∀ i, MemLp (fun φ => v φ i) 2 μ) :
    Integrable (fun φ => (∑ x, ∑ y, conj (v φ x) * (hessian H φ x y : ℂ) * v φ y).re) μ := by
  simp only [Complex.re_sum]
  apply integrable_finsetSum
  intro x _
  apply integrable_finsetSum
  intro y _
  let ws : Fin 2 → TorusField N := fun k => Pi.single (![x,y] k) 1
  have hc : Continuous (fun φ => hessian H φ x y) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => TorusField N) ℝ ws).continuous.comp
      (hH.continuous_iteratedFDeriv (m := 2) (by simp))
  have hm (i : TorusSite N) := (hv i).aestronglyMeasurable
  have hmH : AEStronglyMeasurable (fun φ => (hessian H φ x y : ℂ)) μ :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable
  have he : AEStronglyMeasurable
      (fun φ => ((conj (v φ x) * (hessian H φ x y : ℂ)) * v φ y).re) μ :=
    Complex.continuous_re.comp_aestronglyMeasurable
      ((((RCLike.conjCLE (K := ℂ)).continuous.comp_aestronglyMeasurable (hm x)).mul hmH).mul (hm y))
  refine (((hv x).norm.integrable_mul (hv y).norm).const_mul B).mono' he (ae_of_all _ fun φ => ?_)
  calc
    ‖(conj (v φ x) * (hessian H φ x y : ℂ) * v φ y).re‖ ≤
      ‖conj (v φ x) * (hessian H φ x y : ℂ) * v φ y‖ := Complex.abs_re_le_norm _
    _ ≤ _ := by
      change ‖conj (v φ x) * (hessian H φ x y : ℂ) * v φ y‖ ≤ B * (‖v φ x‖ * ‖v φ y‖)
      simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      rw [← mul_assoc, mul_comm B]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hK φ x y) (norm_nonneg _)) (norm_nonneg _)

/-- At the testing scale the Hessian of the level test has uniformly
bounded squared norm. The estimate uses the true Bochner integral. -/
public theorem tested_hessian_bound (hTest : TestedEquation.Stmt) (hBochner : BochnerIdentity.Stmt)
    (hTune : TunedMass.Stmt) (hB : BoundsAtEveryField.Stmt)
    (hMatrix : TransferMatrix.ExistsUnique.Stmt) (hSpin : SpinPotential.Regular.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (T : TunedFlow D g) (M : ℕ), 1 ≤ M → ∀ j ≤ M,
      ∀ (A : ℝ → ℝ) (Z : ℝ → TorusField (D.side M) → ℂ)
        (G : ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        IsResponseFamily (T.gibbs M) (wave 0) (waveCoeff 0) A Z G →
      ∀ α R : ℝ, 1 / 2 ≤ α → 0 < R →
        let σ := D.ell j ^ 2 / R ^ 2
        let μ := T.law M j
        T.coup M j ≤ σ →
      ∀ (z f : TorusField (D.levSide M j) → ℂ)
        (v : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
        z ∈ sectorPerp μ 0 → sqNorm μ z ≤ 1 →
        IsFormResolvent μ (sectorPerp μ 0) (α * σ) z f v →
        ∃ (h : TorusField (D.levSide M j) → ℂ)
          (U : TorusField (D.levSide M j) → TorusSite (D.levSide M j) → TorusSite (D.levSide M j) → ℂ),
          IsWeakGenerator μ f v h ∧ (∀ x, IsWeakGrad μ (fun φ => v φ x) (fun φ y => U φ x y)) ∧
          Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ C ∧ Real.sqrt (sqNorm μ h).toReal ≤ C ∧
          (∑ x, ∑ y, ∫⁻ φ, ‖U φ x y‖ₑ ^ 2 ∂μ).toReal ≤ K := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and hTest
    (MobilityAux.tunedEventually_and hBochner (tuned_link_hessian hTune hB hMatrix hSpin)))
  intro D hD
  obtain ⟨⟨C, hC, hTest⟩, hBoc, B, hBpos, _, _, hLink⟩ := hD
  refine ⟨C, hC, (1 + B) * C ^ 2, by positivity, ?_⟩
  filter_upwards [hTest, hBoc, hLink] with g hTest hBoc hLink
  intro T M hM j hj A Z G hResp α R hα hR σ μ hgj z f v hz hzN hf
  have hzero : (foldMomentum (0 : TorusSite (D.side M)) : TorusSite (D.levSide M j)) = 0 := by
    funext x
    simp [foldMomentum]
  have h := hTest T M hM 0 A Z G hResp j hj α hα R hR hgj
  change (foldMomentum (0 : TorusSite (levelSide D.Q D.b M 0)) :
    TorusSite (levelSide D.Q D.b M j)) = 0 at hzero
  dsimp only at h
  simp only [hzero] at h
  have ht := h z hz hzN f v hf
  obtain ⟨h, hg⟩ := ht.1
  have hn : σ * Real.sqrt (sqNorm μ f).toReal + Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal +
      Real.sqrt (sqNorm μ h).toReal ≤ C := ht.2.1 h hg
  have hV : Real.sqrt σ * Real.sqrt (sqNormField μ v).toReal ≤ C := by
    have hs : 0 ≤ σ * Real.sqrt (sqNorm μ f).toReal := by dsimp [σ]; positivity
    linarith only [hn, hs, Real.sqrt_nonneg (sqNorm μ h).toReal]
  have hH : Real.sqrt (sqNorm μ h).toReal ≤ C := by
    have hs : 0 ≤ σ := by dsimp [σ]; positivity
    linarith only [hn, mul_nonneg hs (Real.sqrt_nonneg (sqNorm μ f).toReal),
      mul_nonneg (Real.sqrt_nonneg σ) (Real.sqrt_nonneg (sqNormField μ v).toReal)]
  obtain ⟨⟨U, hU⟩, hEq⟩ := hBoc T M hM j hj f v h hg
  obtain ⟨hS, hLo, hBnd⟩ := (hLink T M hM).2 j hj
  have hInt := tested_hessian_integrable hS.1 hBnd v hg.1.2.1
  refine ⟨h, U, hg, hU, hV, hH, ?_⟩
  have hh := bochner_bound_of_lower v h U hg.1.2.1 hInt _ hLo (hEq U hU)
  exact tested_bochner_bound (by dsimp [σ]; positivity) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    hBpos.le hgj hV hH hh

end Phi44.Proofs.TwoGrad
