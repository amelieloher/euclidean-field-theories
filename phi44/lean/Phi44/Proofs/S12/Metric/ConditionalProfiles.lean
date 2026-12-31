module

public import Phi44.Proofs.S12.Metric.ConditionalMoments

/-!
# Single-site profiles for the differentiated step

The conditional moment estimate at paper lines 3879–3887 supplies
the first norm used for the Gaussian term and the second norms used
with the link errors. The bounds all hold at a common reduced
exponential rate.
-/

open Filter MeasureTheory Finset Real
open scoped ENNReal

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]

/-- At each site, the eighth norm controls the second norm under a
probability law, with the same upper bound. -/
public theorem metric_second_of_eighth {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : eLpNorm f 8 μ ≤ ENNReal.ofReal K) :
    MemLp f 2 μ ∧ lpNorm f 2 μ ≤ K := by
  have hh : eLpNorm f 2 μ ≤ ENNReal.ofReal K :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans h
  exact ⟨hh.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hK)⟩

/-- The common site profiles needed for the Gaussian, old-error and
fresh derivative terms. The moment constants are independent of the
blocking factor. -/
public theorem metric_conditional_site_profiles {c₀ ζ C A c : ℝ} (hc₀ : 0 < c₀)
    (hc : c ≤ c₀ / 2) (hC : 0 ≤ C) (hA : 8 * C ≤ A) (haA : 2 ≤ A)
    (hsmall : A * (b : ℝ) ^ (-ζ) * (exp (4 * c₀) * coerciveExpMass (c₀ / 2)) ≤ 1)
    (μ : Measure (TorusField (b * N))) (φ' : TorusField N)
    (hmean : ∀ u : TorusSite (b * N), |∫ x, x u ∂μ| ≤
      1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c₀ * torusDist u (scaleSite b y) / b) * |φ' y|)
    (hsub : ∀ (u : TorusSite (b * N)) (t : ℝ),
      Integrable (fun x => exp (t * (x u - ∫ w, w u ∂μ))) μ ∧
      ∫ x, exp (t * (x u - ∫ w, w u ∂μ)) ∂μ ≤ exp (C * t ^ 2)) :
    let L := 2 * exp (C / 4 + A + 4 * c₀)
    let L₂ := √(2 * exp (4 * C + A + 4 * c₀))
    (∀ u : TorusSite (b * N), Integrable (fun φ => exp (|φ u| / 2)) μ ∧
      ∫ φ, exp (|φ u| / 2) ∂μ ≤ L * ∑ q, exp (-c * torusDist u (scaleSite b q) / b + |φ' q| / 4)) ∧
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ u : TorusSite (b * N), MemLp (fun φ => exp |a * φ u|) 2 μ ∧
      lpNorm (fun φ => exp |a * φ u|) 2 μ ≤
        L₂ * ∑ q, exp (-c * torusDist u (scaleSite b q) / b) * exp |φ' q / 4| := by
  intro L L₂
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hc' : c ≤ c₀ := hc.trans (by linarith only [hc₀])
  constructor
  · intro u
    have hh := metric_conditional_exp_abs hc₀ (a := 1 / 2) (by norm_num)
      (by linarith only [hA, hC]) (by linarith only [haA]) hsmall μ φ' hmean hsub u
    simp only [one_div, inv_mul_eq_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hh
    have hK : 2 * exp (C * (2 : ℝ)⁻¹ ^ 2 + A + 4 * c₀) = L := by
      dsimp only [L]
      congr 2
      ring
    rw [hK] at hh
    refine ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_left ?_ (by dsimp only [L]; positivity))⟩
    refine sum_le_sum fun y _ => exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_right hc' (coercive_dist_nonneg u (scaleSite b y))
    simp only [neg_mul, neg_div]
    linarith only [div_le_div_of_nonneg_right h hb.le]
  · intro a ha u
    obtain ⟨ha₀, ha₁⟩ := ha
    have h := mul_le_mul_of_nonneg_left ha₁ (show 0 ≤ 8 * C by positivity)
    have hh := metric_conditional_exp_abs_two hc₀ ha₀ (by nlinarith only [h, hA])
      (by linarith only [ha₁, haA]) hsmall μ φ' hmean hsub u
    simp only [abs_mul, abs_of_nonneg ha₀]
    refine ⟨hh.1, hh.2.trans ?_⟩
    apply mul_le_mul _ _ (sum_nonneg fun _ _ => exp_nonneg _) (sqrt_nonneg _)
    · apply sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      have ha₂ : (2 * a) ^ 2 ≤ 4 := by
        have h := pow_le_pow_left₀ ha₀ ha₁ 2
        nlinarith only [h]
      linarith only [mul_le_mul_of_nonneg_left ha₂ hC]
    · refine sum_le_sum fun y _ => ?_
      rw [← exp_add]
      apply exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hc (coercive_dist_nonneg u (scaleSite b y))
      simp only [neg_mul, neg_div]
      linarith only [div_le_div_of_nonneg_right h hb.le]

end Phi44.Proofs
