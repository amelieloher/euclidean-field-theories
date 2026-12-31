module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Statements.Foundations.S7.FirstObservationPosterior
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.BareProjection
import Phi44.Proofs.S8b.Exports.PosteriorVariance
import Phi44.Proofs.S8b.Exports.SpinForce
import Phi44.Proofs.S8b.Exports.ProjectionBounds

/-! The projected cubic force bound of Proposition 8.22, paper lines 2652–2656. -/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

private theorem exports_spin_cube_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 6 μ) :
    MemLp (fun z => f z ^ 3) 2 μ := by
  have h := hf.norm_rpow_div (3 : ℝ≥0∞)
  have he : (6 : ℝ≥0∞) / 3 = 2 := by
    rw [← show (2 : ℝ≥0∞) * 3 = 6 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  rw [he, ENNReal.toReal_ofNat] at h
  refine h.congr_norm (hf.aestronglyMeasurable.pow 3) (Filter.Eventually.of_forall fun z => ?_)
  change ‖‖f z‖ ^ (3 : ℝ)‖ = ‖f z ^ 3‖
  simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, norm_pow,
    Real.norm_of_nonneg (norm_nonneg _)]

/-- The two posterior errors give the uniform projected-generator bound. -/
public theorem exports_spin_force_estimate (hD : FlowDomain.Stmt) (hChain : LevelLawChain.Stmt)
    (hs : FirstObservationPosterior.site.Stmt) :
    ∃ B > (0 : ℝ), ∀ {b Q M : ℕ} [NeZero b] [NeZero Q] {C K r mass g : ℝ} {n : ℕ}
      (_hg : 0 < g) (_hmass : -60 ≤ mass) (_hC : 0 ≤ C) (_hK : 0 ≤ K)
      (_hmom : SubGaussianMoments b Q M C mass g n) (p : TorusSite (levelSide Q b M 0)),
      let μ := spinLaw b Q M mass g
      let ν := levelLaw b Q M mass g 0
      let X := wave p
      MemLp X 2 μ → 0 < sqNorm μ X →
      (∀ F, IsOddObservable p r 1 B F →
        sqNorm ν (perpPart ν X F) ≤ ENNReal.ofReal ((K * B) ^ 2)) →
      sqNorm μ (perpPart μ X (generator (gibbsEnergy (levelSide Q b M 0) mass g) X)) ≤
        ENNReal.ofReal ((Real.sqrt (2 * (C * Real.sqrt 6) ^ 6 + 2 * (K * B) ^ 2) * g) ^ 2) := by
  obtain ⟨B, hB, hpost⟩ := exports_bare_cubic_conditional_bound hs
  refine ⟨B, hB, ?_⟩
  intro b Q M _ _ C K r mass g n hg hmass hC hK hmom p μ ν X hX hp hObs
  let N := levelSide Q b M 0
  let F (φ : TorusField N) := wave p (fun x => φ x ^ 3)
  let P := spinCondExp N mass g F
  have hsite (i : TorusSite N) : MemLp (fun φ => φ i) 6 μ := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    · exact ((hmom 6 (by norm_num)).2 i).trans_lt ENNReal.ofReal_lt_top
    · exact (measurable_pi_apply i).aestronglyMeasurable
  have hFL : MemLp F 2 μ := by
    unfold F wave
    exact memLp_finsetSum _ fun i _ => ((exports_spin_cube_memLp (hsite i)).ofReal).const_mul _
  have hF : Measurable F := by
    unfold F wave
    fun_prop
  have ho : IsOddObservable p r 1 B P := hpost N mass hmass g hg p r
  have hPP := hObs P ho
  have hVar := exports_bare_cubic_fluctuation_bound hs hD hChain hg hC hmom p
  have hproj := exports_bare_projected_bound hD hChain hg p F P hF ho.1.continuous.measurable hFL hX hp hVar hPP
  let D := 2 * (C * Real.sqrt 6) ^ 6 + 2 * (K * B) ^ 2
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hE : 2 * ENNReal.ofReal ((C * Real.sqrt 6) ^ 6) +
      2 * ENNReal.ofReal ((K * B) ^ 2) = ENNReal.ofReal D := by
    simp only [← ENNReal.ofReal_ofNat (n := 2)]
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hE] at hproj
  have he : generator (gibbsEnergy N mass g) X =
      (-((omegaSymbol (torusMomentum p) + mass : ℝ) : ℂ)) • X + (-(g : ℂ)) • F := by
    funext φ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [neg_mul, sub_eq_add_neg] using exports_spin_generator mass g p φ
  have hZ : perpPart μ X (((-((omegaSymbol (torusMomentum p) + mass : ℝ) : ℂ))) • X) = 0 := by
    let a : ℂ := -((omegaSymbol (torusMomentum p) + mass : ℝ) : ℂ)
    have h := exports_perpPart_add_smul hX (MemLp.zero : MemLp (0 : TorusField N → ℂ) 2 μ) hX a
    have hz : perpPart μ X 0 = 0 := by funext φ; simp [perpPart, l2Inner]
    simpa only [zero_add, hz, exports_perpPart_self hX hp, smul_zero] using h
  rw [he, exports_perpPart_add_smul hX (hX.const_smul _) hFL, hZ, zero_add]
  let U := perpPart μ X F
  have hU := exports_memLp_perpPart hX hFL
  change sqNorm μ U ≤ ENNReal.ofReal D at hproj
  have hU' : lpNorm U 2 μ ^ 2 ≤ D := by
    rw [exports_sqNorm_eq_lpNorm_sq hU, ENNReal.ofReal_le_ofReal_iff hD₀] at hproj
    exact hproj
  rw [exports_sqNorm_eq_lpNorm_sq (hU.const_smul (-(g : ℂ))), lpNorm_const_smul,
    coe_nnnorm, norm_neg, Complex.norm_real, Real.norm_of_nonneg hg.le]
  apply ENNReal.ofReal_le_ofReal
  change (g * lpNorm U 2 μ) ^ 2 ≤ (Real.sqrt D * g) ^ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hD₀, mul_comm D]
  exact mul_le_mul_of_nonneg_left hU' (sq_nonneg _)

end Phi44.Proofs
