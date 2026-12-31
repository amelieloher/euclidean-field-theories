module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S1011.LevelLaw
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.FirstJoint
import Phi44.Proofs.S8b.Exports.Smoothing
import Phi44.Proofs.S8b.Exports.Wave
import Phi44.Proofs.S8b.Exports.ObservationMoments
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1011.Cov.GaussianNoise

/-!
# Transferring a projection through the first observation

The first-observation fluctuation and the projected conditional mean
bound the projection of the bare observable, as in paper line 2654.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal Matrix

private theorem lintegral_sq_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → ℂ} (hF : MemLp F 2 μ) :
    ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂μ) = ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ := by
  rw [ofReal_integral_eq_lintegral_ofReal (hF.integrable_norm_pow (p := 2) (by decide))
    (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The squared projection estimate used for the bare cubic force.
The factor two comes from the triangle estimate on the joint law. -/
public theorem exports_bare_projected_bound (hD : FlowDomain.Stmt) (hChain : LevelLawChain.Stmt)
    {b Q M : ℕ} [NeZero b] [NeZero Q] {mass g : ℝ} (hg : 0 < g) :
    let N := levelSide Q b M 0
    let μ := spinLaw b Q M mass g
    let ν := levelLaw b Q M mass g 0
    ∀ (p : TorusSite N) (F P : TorusField N → ℂ),
      Measurable F → Measurable P → MemLp F 2 μ → MemLp (wave p) 2 μ →
      0 < sqNorm μ (wave p) →
      ∀ {A B : ℝ≥0∞},
      (∫⁻ u, ∫⁻ φ, ‖F φ - P u‖ₑ ^ 2 ∂spinConditionalLaw N mass g u ∂ν) ≤ A →
      sqNorm ν (perpPart ν (wave p) P) ≤ B →
      sqNorm μ (perpPart μ (wave p) F) ≤ 2 * A + 2 * B := by
  intro N μ ν p F P hF hP hFL hX hpos
  have hmin (a : ℂ) : sqNorm μ (perpPart μ (wave p) F) ≤ sqNorm μ (F - a • wave p) := by
    rw [exports_sqNorm_eq_lpNorm_sq (exports_memLp_perpPart hX hFL),
      exports_sqNorm_eq_lpNorm_sq (hFL.sub (hX.const_smul a))]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ lpNorm_nonneg (exports_perpPart_lpNorm_le_sub hX hFL hpos a) 2)
  intro A B hA hB
  let a := l2Inner ν (wave p) P / ((sqNorm ν (wave p)).toReal : ℂ)
  let d : ℂ := (1 - omegaSymbol (torusMomentum p) / 64 : ℝ)
  let γ := noiseLaw N
  let T (s : TorusField N) := F s - (a * d) * wave p s
  let G (z : TorusField N) := -(a * wave p z)
  let obs (w : TorusField N × TorusField N) := smoothing N *ᵥ w.1 + w.2
  have hObs : Measurable obs := by unfold obs Matrix.mulVec dotProduct; fun_prop
  have hWave : Measurable (wave p) := (exports_wave_contDiff p).continuous.measurable
  have hEq : ν = (μ.prod γ).map obs := (hChain b Q M mass g hg).2.2.2.1
  let : IsProbabilityMeasure μ := (hD b Q M mass g hg).1.isProbabilityMeasure
  let : IsProbabilityMeasure γ := by unfold γ noiseLaw; infer_instance
  have hTL : MemLp T 2 μ := hFL.sub (hX.const_mul _)
  have hn := covariance_first_noise N
  have hWL : MemLp (wave p) 2 γ := by
    unfold wave
    exact memLp_finsetSum _ fun x _ => ((hn.1 x).ofReal).const_mul _
  have hGL : MemLp G 2 γ := (hWL.const_mul a).neg
  have hWG : (∫ z, wave p z ∂γ) = 0 := by
    unfold wave
    rw [integral_finsetSum _ (fun x _ => ((hn.1 x).ofReal.integrable (by norm_num)).const_mul _)]
    simp only [integral_const_mul, integral_complex_ofReal, γ, hn.2.1, Complex.ofReal_zero, mul_zero,
      Finset.sum_const_zero]
  have hG₀ : (∫ z, G z ∂γ) = 0 := by
    unfold G
    rw [integral_neg, integral_const_mul, hWG, mul_zero, neg_zero]
  have hsplit (w : TorusField N × TorusField N) :
      F w.1 - a * wave p (obs w) = T w.1 + G w.2 := by
    simp only [obs, wave_add, exports_wave_smoothing, T, G, d]
    ring
  have hlower : sqNorm μ T ≤ ∫⁻ w, ‖F w.1 - a * wave p (obs w)‖ₑ ^ 2 ∂(μ.prod γ) := by
    change (∫⁻ s, ‖T s‖ₑ ^ 2 ∂μ) ≤ _
    simp_rw [hsplit]
    have hsum : MemLp (fun w : TorusField N × TorusField N => T w.1 + G w.2) 2 (μ.prod γ) :=
      (hTL.comp_fst γ).add (hGL.comp_snd μ)
    rw [← lintegral_sq_of_memLp hTL, ← lintegral_sq_of_memLp hsum,
      exports_integral_norm_sq_add_prod hTL hGL hG₀]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
  let J (w : TorusField N × TorusField N) := ‖F w.1 - P (obs w)‖ₑ ^ 2
  let K (w : TorusField N × TorusField N) := ‖perpPart ν (wave p) P (obs w)‖ₑ ^ 2
  have hJ : Measurable J := ((hF.comp measurable_fst).sub (hP.comp hObs)).enorm.pow_const _
  have hRes : Measurable (perpPart ν (wave p) P) := hP.sub (hWave.const_mul a)
  have hK : Measurable K := (hRes.comp hObs).enorm.pow_const _
  have hJint : (∫⁻ w, J w ∂(μ.prod γ)) ≤ A :=
    (exports_first_joint_lintegral hD hChain hg (fun w => ‖F w.1 - P w.2‖ₑ ^ 2)
      (((hF.comp measurable_fst).sub (hP.comp measurable_snd)).enorm.pow_const (2 : ℕ))).trans_le hA
  have hKint : (∫⁻ w, K w ∂(μ.prod γ)) ≤ B := by
    change (∫⁻ w, ‖perpPart ν (wave p) P (obs w)‖ₑ ^ 2 ∂(μ.prod γ)) ≤ B
    rw [← lintegral_map (f := fun u => ‖perpPart ν (wave p) P u‖ₑ ^ 2)
      (hRes.enorm.pow_const _) hObs, ← hEq]
    exact hB
  have hp (w : TorusField N × TorusField N) :
      ‖F w.1 - a * wave p (obs w)‖ₑ ^ 2 ≤ 2 * J w + 2 * K w := by
    let v := F w.1 - P (obs w)
    let u := P (obs w) - a * wave p (obs w)
    change ‖F w.1 - a * wave p (obs w)‖ₑ ^ 2 ≤ 2 * ‖v‖ₑ ^ 2 + 2 * ‖u‖ₑ ^ 2
    rw [show F w.1 - a * wave p (obs w) = v + u by dsimp [v, u]; ring]
    have hn' := norm_add_le v u
    have hh := pow_le_pow_left₀ (norm_nonneg (v + u)) hn' 2
    have he : ‖v + u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      nlinarith only [hh, sq_nonneg (‖v‖ - ‖u‖)]
    simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * ‖v‖ ^ 2) (by positivity : 0 ≤ 2 * ‖u‖ ^ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal he
  refine (hmin (a * d)).trans (hlower.trans ((lintegral_mono hp).trans ?_))
  have h2J : Measurable (fun w => 2 * J w) := measurable_const.mul hJ
  rw [lintegral_add_left h2J, lintegral_const_mul _ hJ, lintegral_const_mul _ hK]
  gcongr

end Phi44.Proofs
