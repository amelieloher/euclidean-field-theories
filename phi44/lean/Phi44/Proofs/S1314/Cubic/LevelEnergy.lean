module

public import Phi44.Proofs.S1314.Cubic.EnergyComparison
public import Phi44.Proofs.S1314.Cubic.LocalComparison
public import Phi44.Proofs.S1314.Cubic.ReferenceUnderGibbs
public import Phi44.Proofs.S1314.Cubic.ScoreOddObservable
public import Phi44.Proofs.S1314.Cubic.SourceErrorNorm
public import Phi44.Proofs.S1314.Cubic.UniformGradient
public import Phi44.Proofs.S1314.Cubic.ZeroWave
import Phi44.Proofs.S12.Metric.WaveDomain
import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Comparing the two energies at a single tuned level

The projected reference polynomial and the interacting source are
compared at the same rate. The local energy observable then passes
through the Gaussian chain comparison from line 4819.
-/

open Matrix MeasureTheory Finset Real
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private theorem odd_growth_two {r B : ℝ} (hB : 0 ≤ B) {F : TorusField N → ℂ}
    (hF : IsOddObservable (0 : TorusSite N) r 1 B F) :
    IsOddObservable (0 : TorusSite N) r 2 B F := by
  refine ⟨hF.1, hF.2.1, hF.2.2.1, ?_⟩
  intro φ a
  refine (hF.2.2.2 φ a).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold envGrowth
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => exp_le_exp.mpr ?_) (by simp; positivity)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, one_mul,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
  linarith only [abs_nonneg (φ y)]

/-- The order-g energy comparison at one level, with explicit
dependence on the lower rate bound. -/
public theorem cubic_level_energy_estimate (ha : GaussianReference.alias.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ)
    {ν t g u s₂ ϱ c P H₀ R₀ r Q W G₀ C₀ C₁ C₂ O D₀ : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hg : 0 < g) (hg₁ : g ≤ 1) (hs : 0 < s₂) (hu : s₂ ≤ u)
    (hc : 0 < c) (hP : 0 ≤ P) (hH₀ : 0 ≤ H₀) (hR₀ : 0 ≤ R₀)
    (hr : 0 < r) (hrϱ : 8 * r ≤ ϱ) (hrc : 8 * r ≤ c / 16)
    (hQ : 0 ≤ Q) (hW : 0 ≤ W) (hG₀ : 0 ≤ G₀) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hO : 0 ≤ O) (hD₀ : 0 ≤ D₀)
    {H : TorusField N → ℝ} (hH : IsRegularEnergy H) [IsProbabilityMeasure (gibbsLaw H)]
    (hC : (refCov b m N ν t).PosDef) (hCov : ∀ i j, |refCov b m N ν t i j| ≤ W)
    (hK : ∀ p, |cubicReferenceKernel b m N ν t u p| ≤
      Q / (N : ℝ) ^ 2 * exp (-(8 * r) * cubicRelativeWeight p))
    (hess : ∀ (φ : TorusField N) (i j : TorusSite N),
      |hessian H φ i j - (refCov b m N ν t)⁻¹ i j| ≤ H₀ * g * envGrowth ϱ 1 ![i, j] φ)
    (hrest : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → DerivBound ϱ n (expandRemainder b m N ν t g H) (R₀ * g ^ 2))
    (hJ : ∀ (x : TorusSite (b ^ m * N)) y, |condMean b 0 m N ν t x y| ≤
      P / ((b : ℝ) ^ m) * exp (-c * torusDist x (scaleSite (b ^ m) y) / (b : ℝ) ^ m))
    (hMom : ∀ i : TorusSite N, ∀ n : ℕ, MemLp (fun φ => φ i) n (gibbsLaw H))
    (hFour : ∀ i : TorusSite N, (∫ φ, φ i ^ 4 ∂gibbsLaw H) ≤ G₀)
    (hwick : ∀ i j, Integrable (fun φ => φ i * φ j - refCov b m N ν t i j) (gibbsLaw H) ∧
      |∫ φ, φ i * φ j - refCov b m N ν t i j ∂gibbsLaw H| ≤ C₁ * g)
    (hOdd : ∀ K F, IsOddObservable (0 : TorusSite N) r 2 K F →
      MemLp F 2 (gibbsLaw H) ∧ sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave 0) F) ≤ ENNReal.ofReal ((O * K) ^ 2))
    (hcmp : ∀ F f, IsStarBound F f → |(∫ φ, F φ ∂gibbsLaw H) - ∫ φ, F φ ∂refLaw b m N ν t| ≤
      C₂ * (g + D₀) * starSum f)
    (hYpos : 0 < sqNorm (gibbsLaw H) (wave (0 : TorusSite N)))
    (hWick : sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave 0) (wickCube b m N ν t 0)) ≤ ENNReal.ofReal (C₀ ^ 2))
    (hMix : sqNorm (gibbsLaw H) (perpPart (gibbsLaw H) (wave 0)
      (generator H (wave 0) + ((ν ^ 2 * g : ℝ) : ℂ) • wickCube b m N ν t 0)) ≤
        ENNReal.ofReal ((C₀ * g ^ 2) ^ 2))
    {z f : TorusField N → ℂ} {G : TorusField N → TorusSite N → ℂ}
    (hf : IsFormResolvent (gibbsLaw H) (sectorPerp (gibbsLaw H) 0) u z f G)
    {S₀ : ℝ} (hS₀ : 0 ≤ S₀)
    (hZ : cubicNorm (gibbsLaw H) (z + ((ν ^ 2 * g : ℝ) : ℂ) •
      perpPart (gibbsLaw H) (wave 0) (wickCube b m N ν t 0)) ≤ S₀ * g ^ 2) :
    let E := H₀ + R₀ + 24 * (P ^ 4 * (2 * (1 + 8 / c)) ^ 4)
    let L := 6 * Q * (1 + (2 + W) * coerciveExpMass (8 * r))
    let P₀ := 3 * Q * (coerciveExpMass (8 * r)) ^ 2 * C₁ + 5 * C₀ * (O * (6 * Q))
    let B₀ := O * (14 * E * L * coerciveExpMass r ^ 3)
    let C₃ := (S₀ + 4 * (B₀ + P₀ * (5 * C₀))) / (2 * Real.sqrt s₂) + 4 * P₀
    let C₄ := 3 * Q * (coerciveExpMass (8 * r)) ^ 2 * Real.sqrt (2 * G₀ + 2 * W ^ 2)
    let C₅ := C₃ * (C₃ + 8 * C₄) + 16 * C₂ * (36 * Q ^ 2 * (1 + W) * (coerciveExpMass (8 * r)) ^ 4)
    let V (φ : TorusField N) (i : TorusSite N) :=
      (sitePartial i (cubicReferenceSolution b m N ν t u) φ : ℂ)
    |(sqNormField (gibbsLaw H) G).toReal / g ^ 2 -
      ν ^ 4 * (sqNormField (refLaw b m N ν t) V).toReal| ≤ C₅ * (g + D₀) := by
  intro E L P₀ B₀ C₃ C₄ C₅ V
  let C := refCov b m N ν t
  let K := cubicReferenceKernel b m N ν t u
  let F (φ : TorusField N) := (cubicReferenceSolution b m N ν t u φ : ℂ)
  let Y := wave (0 : TorusSite N)
  let LY := generator H Y
  let c₀ := cubicProjCoeff (gibbsLaw H) Y F
  let μ := gibbsLaw H
  let μ₀ := refLaw b m N ν t
  let Z (φ : TorusField N) := (cubicScoreCorrection C⁻¹ H (cubicReferenceSolution b m N ν t u) φ : ℂ)
  have hu₀ := hs.trans_le hu
  obtain ⟨h₁, h₂⟩ := cubic_referenceKernel_symmetric m hC hu₀
  have hCt (i j a : TorusSite N) := (cubic_refCov_translate ha hb ho hN m hν ht a i j).1
  have hAt (i j a : TorusSite N) := (cubic_refCov_translate ha hb ho hN m hν ht a i j).2
  have hTr (i j k a : TorusSite N) := cubic_referenceKernel_translate ha hb ho hN m hν ht hC hu₀ a i j k
  obtain ⟨H₂, hH₂⟩ := hH.2.2.2 2 le_rfl
  have hY := cubic_zero_wave_weakGenerator hH.1 hMom hH₂
  have hYn : sqNorm μ Y ≠ (∞ : ℝ≥0∞) := by
    have h := hY.1.1.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hY.1.1.aestronglyMeasurable] at h
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] at h
    intro ht
    change (sqNorm μ Y) ^ (1 / 2 : ℝ) < (∞ : ℝ≥0∞) at h
    rw [ht, ENNReal.top_rpow_of_pos (by norm_num)] at h
    exact (lt_irrefl (∞ : ℝ≥0∞)) h
  have hypos := ENNReal.toReal_pos hYpos.ne' hYn
  obtain ⟨hFV, hReference⟩ := cubic_interacting_reference_form m hC hu₀ hH.1 hMom hH₂ hY hypos
    (cubic_wickTensor_translate C K hCt hTr)
  obtain ⟨_, _, _, hWm⟩ := metric_wave_domain (b := b) (H := H) ⟨hH.1, hH.2.2.2⟩ (fun i => hMom i 6) m ν t
  have hLy := cubic_projected_force_norm hY.1.1 hY.2.1 (hWm 0) hν hg.le hg₁ hC₀ hWick hMix
  have hK' (p : TorusSite N × TorusSite N × TorusSite N) :
      |K p| ≤ Q / (N : ℝ) ^ 2 * exp (-r * cubicRelativeWeight p) := by
    refine (hK p).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    have hh : 0 ≤ cubicRelativeWeight p := add_nonneg (coercive_dist_nonneg ..) (coercive_dist_nonneg ..)
    nlinarith only [mul_nonneg hr.le hh]
  have hFo := odd_growth_two (show 0 ≤ 6 * Q by positivity)
    (cubic_wickTensor_isOddObservable C K h₁ h₂ hCt hTr hQ hK')
  have hZo := cubic_scoreCorrection_isOddObservable m hν hg.le hg₁ hc hP hH₀ hR₀ hH.1 hC hH.2.1 hH.2.2.1.1
    hess hrest hJ K h₁ h₂ hTr hCt hAt hr hrϱ hrc hQ hW hK hCov
  obtain ⟨hFm, hFp⟩ := hOdd _ _ hFo
  obtain ⟨hZm, hZp⟩ := hOdd _ _ hZo
  have hr8 : 0 < 8 * r := mul_pos (by norm_num) hr
  have hMass := (coerciveExpMass_pos hr).le
  have hMass8 := (coerciveExpMass_pos hr8).le
  have hEr : 0 ≤ E := add_nonneg (add_nonneg hH₀ hR₀) (by positivity)
  have hLr : 0 ≤ L := mul_nonneg (mul_nonneg (by norm_num) hQ)
    (add_nonneg zero_le_one (mul_nonneg (add_nonneg (by norm_num) hW) hMass8))
  have hFoNorm := cubic_norm_le_of_sq_le (mul_nonneg hO (mul_nonneg (by norm_num) hQ)) hFp
  have hCost : 0 ≤ 14 * E * L * coerciveExpMass r ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hEr) hLr) (pow_nonneg hMass 3)
  have hZoNorm : cubicNorm μ (perpPart μ Y Z) ≤ B₀ * g := by
    have hh := cubic_norm_le_of_sq_le (mul_nonneg hO (mul_nonneg hCost hg.le)) hZp
    exact hh.trans_eq (by dsimp only [B₀]; ring)
  have hVY : l2InnerField μ (cubicZeroWaveGradient N) (cubicZeroWaveGradient N) = 1 :=
    cubic_zero_wave_gradient_energy
  have hMean := cubic_zero_wave_gradient_pairing hFV.2.1
    (fun x => cubic_localized_grad_mean C K h₁ h₂ hr8 hQ (mul_nonneg hC₁ hg.le)
      hK μ hwick x)
  have hc₀ : ‖c₀‖ ≤ P₀ * g := by
    refine (cubic_projection_coefficient_bound hFV hY hypos hVY).trans ?_
    have h := add_le_add hMean (mul_le_mul hLy hFoNorm (Real.sqrt_nonneg _) (by positivity))
    exact h.trans_eq (by dsimp only [P₀]; ring)
  have hVnorm := cubic_wick_gradient_uniform C K h₁ h₂ hr8 hQ hW hG₀
    hK hCov hMom hFour
  have hV₀ (i : TorusSite N) : MemLp (fun φ => V φ i) 2 μ₀ :=
    (cubic_gaussian_form_resolvent m hC hu₀).2.2.1.2.1 i
  have hcomp := cubic_local_gradient_comparison C K h₁ h₂ hCt hTr μ μ₀
    (fun a F => cubic_gibbs_translate H hH.2.2.1.1 a F)
    (fun a F => by
      dsimp only [μ₀]
      rw [cubic_refLaw_eq_gibbs hC]
      exact cubic_gibbs_translate _ (cubic_quadratic_translate _ hAt) a F)
    hr8 hQ hW (mul_nonneg hC₂ (add_nonneg hg.le hD₀)) hK hCov hcmp hFV.2.1 hV₀
  have hP₀ : 0 ≤ P₀ := add_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ) (sq_nonneg _)) hC₁)
    (mul_nonneg (mul_nonneg (by norm_num) hC₀) (mul_nonneg hO (mul_nonneg (by norm_num) hQ)))
  have hB₀ : 0 ≤ B₀ := mul_nonneg hO hCost
  have hFiveC₀ : 0 ≤ 5 * C₀ := mul_nonneg (by norm_num) hC₀
  have hrem := cubic_comparison_datum_bound hY.1.1 hY.2.1 (hWm 0) hZm hf.1 hν hg hg₁ hS₀ hB₀
    hFiveC₀ hP₀ hZ hZoNorm hLy hc₀
  have hVyn : cubicFieldNorm μ (cubicZeroWaveGradient N) ≤ 1 := by
    have he := cubic_fieldNorm_self_pairing hY.1.2.1
    rw [hVY, ← Complex.ofReal_one, Complex.ofReal_inj] at he
    unfold cubicFieldNorm
    rw [← he, Real.sqrt_one]
  let D := S₀ + 4 * (B₀ + P₀ * (5 * C₀))
  let C₆ := D / (2 * Real.sqrt u) + ν ^ 2 * P₀
  let J := 36 * Q ^ 2 * (1 + W) * (coerciveExpMass (8 * r)) ^ 4
  have hD : 0 ≤ D := add_nonneg hS₀
    (mul_nonneg (by norm_num) (add_nonneg hB₀ (mul_nonneg hP₀ hFiveC₀)))
  have hJ₀ : 0 ≤ J := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Q)) (add_nonneg zero_le_one hW))
    (pow_nonneg hMass8 4)
  have hΔ : 0 ≤ C₂ * (g + D₀) * J := mul_nonneg (mul_nonneg hC₂ (add_nonneg hg.le hD₀)) hJ₀
  have hC₄ : 0 ≤ C₄ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ) (sq_nonneg _))
    (Real.sqrt_nonneg _)
  have hEn := cubic_normalized_energy_comparison (cubicSectorSubmodule μ 0 hY.1.1) hu₀ hg hg₁
    hC₄ hD hP₀ hΔ hf hReference hFV.2.1 hY.1.2.1 hVyn hrem hc₀ hVnorm hcomp
  have hνpos : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hν.1
  have hνsq : ν ^ 2 ≤ 4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hν.2) (show 0 ≤ ν + 2 by positivity)]
  have hν₄ := pow_le_pow_left₀ (sq_nonneg ν) hνsq 2
  rw [← pow_mul] at hν₄
  norm_num at hν₄
  have h₆ : C₆ ≤ C₃ := add_le_add (div_le_div_of_nonneg_left hD (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu) (by norm_num))) (mul_le_mul_of_nonneg_right hνsq hP₀)
  have hC₆ : 0 ≤ C₆ := add_nonneg (div_nonneg hD (by positivity)) (mul_nonneg (sq_nonneg ν) hP₀)
  have hC₃ := hC₆.trans h₆
  have h₇ : 2 * ν ^ 2 * C₄ ≤ 8 * C₄ := by
    linarith only [mul_le_mul_of_nonneg_right hνsq hC₄]
  have hU := mul_le_mul h₆ (add_le_add h₆ h₇)
    (add_nonneg hC₆ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ν)) hC₄)) hC₃
  have hE' := add_le_add
    (mul_le_mul hU (show g ≤ g + D₀ by linarith only [hD₀])
      hg.le (mul_nonneg hC₃ (add_nonneg hC₃ (mul_nonneg (by norm_num) hC₄))))
    (mul_le_mul_of_nonneg_right hν₄ hΔ)
  exact hEn.trans (hE'.trans_eq (by dsimp only [C₅, J]; ring))

end Phi44.Proofs
