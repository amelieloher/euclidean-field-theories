module

public import Phi44.Proofs.S1314.Cubic.ContinuumScaling

/-!
# Continuous cutoff for the cubic momentum sum

A large-radius cutoff removes wrapping, and a small-leg cutoff
removes the singular denominators. The remaining integrand is
jointly continuous in rate, stiffness, and momenta.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

@[expose] public noncomputable def cubicMomentumMax (q : CubicMomentumSpace) : ℝ :=
  max ‖q.1‖ (max ‖q.2‖ ‖q.1 + q.2‖)

@[expose] public noncomputable def cubicMomentumMin (q : CubicMomentumSpace) : ℝ :=
  min ‖q.1‖ (min ‖q.2‖ ‖q.1 + q.2‖)

@[expose] public noncomputable def cubicMomentumCutoff (ρ R : ℝ) (q : CubicMomentumSpace) : ℝ :=
  min 1 (max 0 (2 - cubicMomentumMax q / R)) *
    min 1 (max 0 (cubicMomentumMin q / ρ - 1))

/-- The low and high cutoffs take values in the unit interval. -/
public theorem cubic_momentum_cutoff_range (ρ R : ℝ) (q : CubicMomentumSpace) :
    cubicMomentumCutoff ρ R q ∈ Icc (0 : ℝ) 1 := by
  unfold cubicMomentumCutoff
  refine ⟨mul_nonneg (le_min zero_le_one (le_max_left ..)) (le_min zero_le_one (le_max_left ..)), ?_⟩
  exact (mul_le_of_le_one_left (le_min zero_le_one (le_max_left ..)) (min_le_left ..)).trans (min_le_left ..)

/-- The cutoff equals one on the inner annulus. -/
public theorem cubic_momentum_cutoff_one {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (q : CubicMomentumSpace)
    (hmax : cubicMomentumMax q ≤ R) (hmin : 2 * ρ ≤ cubicMomentumMin q) :
    cubicMomentumCutoff ρ R q = 1 := by
  unfold cubicMomentumCutoff
  have hh := (div_le_one hR).mpr hmax
  have hl := (le_div_iff₀ hρ).mpr hmin
  rw [min_eq_left (le_max_of_le_right (by linarith only [hh])),
    min_eq_left (le_max_of_le_right (by linarith only [hl])), one_mul]

/-- The cutoff vanishes above the outer radius or below the inner leg
threshold. -/
public theorem cubic_momentum_cutoff_zero {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (q : CubicMomentumSpace)
    (h : 2 * R ≤ cubicMomentumMax q ∨ cubicMomentumMin q ≤ ρ) :
    cubicMomentumCutoff ρ R q = 0 := by
  unfold cubicMomentumCutoff
  rcases h with h | h
  · have hh := (le_div_iff₀ hR).mpr h
    have he : 2 - cubicMomentumMax q / R ≤ 0 := by linarith only [hh]
    rw [max_eq_left he, min_eq_right zero_le_one, zero_mul]
  · have hh := (div_le_one hρ).mpr h
    have he : cubicMomentumMin q / ρ - 1 ≤ 0 := by linarith only [hh]
    rw [max_eq_left he, min_eq_right zero_le_one, mul_zero]

@[expose] public noncomputable def cubicCutoffWeight (ρ R umin : ℝ)
    (u ν : ℝ) (q : CubicMomentumSpace) : ℝ :=
  let v := max (1 / 4) ν
  let a := v * (max ρ ‖q.1‖) ^ 2
  let b := v * (max ρ ‖q.2‖) ^ 2
  let c := v * (max ρ ‖q.1 + q.2‖) ^ 2
  cubicMomentumCutoff ρ R q / (a * b * c * (max umin u + a + b + c) ^ 2)

/-- The nonsingular formula extends continuously to all real
parameter values by clamping the positive rates and stiffnesses. -/
public theorem cubic_cutoffWeight_continuous {ρ R umin : ℝ} (hρ : 0 < ρ) (hmin : 0 < umin) :
    Continuous (fun z : (ℝ × ℝ) × CubicMomentumSpace => cubicCutoffWeight ρ R umin z.1.1 z.1.2 z.2) := by
  unfold cubicCutoffWeight
  apply Continuous.div
  · unfold cubicMomentumCutoff cubicMomentumMin cubicMomentumMax
    fun_prop
  · fun_prop
  · intro z
    have hv : 0 < max (1 / 4 : ℝ) z.1.2 := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_left ..)
    have hu : 0 < max umin z.1.1 := hmin.trans_le (le_max_left ..)
    have hh (q : EuclideanSpace ℝ (Fin 4)) : 0 < max ρ ‖q‖ := hρ.trans_le (le_max_left ..)
    have ha := mul_pos hv (pow_pos (hh z.2.1) 2)
    have hb := mul_pos hv (pow_pos (hh z.2.2) 2)
    have hc := mul_pos hv (pow_pos (hh (z.2.1 + z.2.2)) 2)
    exact (mul_pos (mul_pos (mul_pos ha hb) hc)
      (pow_pos (add_pos (add_pos (add_pos hu ha) hb) hc) 2)).ne'

/-- On the physical parameter interval the clamped formula is
exactly the continuum integrand times the cutoff. -/
public theorem cubic_cutoffWeight_eq {ρ R umin u ν : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hu : umin ≤ u) (hν : 1 / 4 ≤ ν) (q : CubicMomentumSpace) :
    cubicCutoffWeight ρ R umin u ν q = cubicMomentumCutoff ρ R q * cubicContinuumWeight ν u q := by
  by_cases h : cubicMomentumMin q ≤ ρ
  · simp only [cubicCutoffWeight, cubic_momentum_cutoff_zero hρ hR q (Or.inr h), zero_div, zero_mul]
  · have hh := lt_of_not_ge h
    have h₁ := hh.le.trans (min_le_left ‖q.1‖ _)
    have h₂ := hh.le.trans ((min_le_right ‖q.1‖ _).trans (min_le_left ‖q.2‖ _))
    have h₃ := hh.le.trans ((min_le_right ‖q.1‖ _).trans (min_le_right ‖q.2‖ _))
    have hν' : (4 : ℝ)⁻¹ ≤ ν := by simpa only [one_div] using hν
    have he : max (4 : ℝ)⁻¹ ν = ν := max_eq_right hν'
    simp only [cubicCutoffWeight, max_eq_right hu, he,
      max_eq_right h₁, max_eq_right h₂, max_eq_right h₃, cubicContinuumWeight, div_eq_mul_inv, one_mul]

private theorem momentum_scale_core (a b d : ℝ) (hd : 0 ≤ d) (q : CubicMomentumSpace)
    (hq : q ∈ cubicMomentumCore a b) :
    cubicMomentumMax (d • q) ≤ d * b ∧ d * a ≤ cubicMomentumMin (d • q) := by
  obtain ⟨h₁, h₂, h₃⟩ := hq
  simp only [cubicMomentumMax, cubicMomentumMin, Prod.smul_fst, Prod.smul_snd, ← smul_add, norm_smul,
    Real.norm_of_nonneg hd, max_le_iff, le_min_iff]
  exact ⟨⟨mul_le_mul_of_nonneg_left h₁.2 hd, mul_le_mul_of_nonneg_left h₂.2 hd,
    mul_le_mul_of_nonneg_left h₃.2 hd⟩, ⟨mul_le_mul_of_nonneg_left h₁.1 hd,
    mul_le_mul_of_nonneg_left h₂.1 hd, mul_le_mul_of_nonneg_left h₃.1 hd⟩⟩

/-- After uniform scaling of the annulus into the cutoff, the
normalized continuum integral differs from the rate-one value
by at most the core tail. -/
public theorem cubic_continuum_cutoff_error {ρ R umin ν u a b : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hu : 0 < u) (hmin : umin ≤ u) (hν : 1 / 4 ≤ ν)
    (ha : 2 * ρ ≤ Real.sqrt (u / ν) * a) (hb : Real.sqrt (u / ν) * b ≤ R) :
    |(6 / (2 * Real.pi) ^ 8) * (u * ν ^ 4 * ∫ q, cubicCutoffWeight ρ R umin u ν q) - cubicIntegral| ≤
      (6 / (2 * Real.pi) ^ 8) * ∫ q in (cubicMomentumCore a b)ᶜ, cubicContinuumWeight 1 1 q := by
  let d := Real.sqrt (u / ν)
  let χ := cubicMomentumCutoff ρ R
  let K := cubicContinuumWeight 1 1
  let C := cubicMomentumCore a b
  let m := (6 : ℝ) / (2 * Real.pi) ^ 8
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hνpos : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hν
  have hχ (q : CubicMomentumSpace) : χ (d • q) ∈ Icc (0 : ℝ) 1 := cubic_momentum_cutoff_range ..
  have hK : Integrable K volume := cubic_continuum_at_one.1
  have hK₀ (q : CubicMomentumSpace) : 0 ≤ K q := cubic_continuum_nonneg zero_le_one 1 q
  have hχc : Continuous χ := by unfold χ cubicMomentumCutoff cubicMomentumMin cubicMomentumMax; fun_prop
  have hχω : Integrable (fun q => χ (d • q) * K q) volume :=
    hK.mono' (by exact (hχc.measurable.comp (by fun_prop)).aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (mul_nonneg (hχ q).1 (hK₀ q))]
        exact mul_le_of_le_one_left (hK₀ q) (hχ q).2)
  have hc : MeasurableSet C := cubic_momentumCore_measurable ..
  have hI : (∫ q, χ (d • q) * K q) ≤ ∫ q, K q :=
    integral_mono hχω hK (fun q => mul_le_of_le_one_left (hK₀ q) (hχ q).2)
  have htail : (∫ q, K q) - (∫ q, χ (d • q) * K q) ≤ ∫ q in Cᶜ, K q := by
    rw [← integral_sub hK hχω, ← integral_indicator hc.compl]
    refine integral_mono (hK.sub hχω) (hK.indicator hc.compl) fun q => ?_
    change K q - χ (d • q) * K q ≤ _
    by_cases hq : q ∈ C
    · obtain ⟨hMq, hmq⟩ := momentum_scale_core a b d (Real.sqrt_nonneg _) q hq
      rw [show χ (d • q) = 1 from cubic_momentum_cutoff_one hρ hR _ (hMq.trans hb) (ha.trans hmq),
        indicator_of_notMem (show q ∉ Cᶜ from fun h => h hq), one_mul, sub_self]
    · rw [indicator_of_mem hq]
      exact sub_le_self _ (mul_nonneg (hχ q).1 (hK₀ q))
  simp_rw [cubic_cutoffWeight_eq hρ hR hmin hν]
  rw [cubic_continuum_rescale hνpos hu χ, ← cubic_continuum_at_one.2]
  change |m * (∫ q, χ (d • q) * K q) - m * (∫ q, K q)| ≤ m * ∫ q in Cᶜ, K q
  rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hm (sub_nonneg.mpr hI))]
  exact mul_le_mul_of_nonneg_left htail hm

end Phi44.Proofs
