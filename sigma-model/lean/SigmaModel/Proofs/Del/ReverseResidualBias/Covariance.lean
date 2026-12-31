module

public import SigmaModel.Statements.Del.ReverseBias
public import SigmaModel.Proofs.Del.ReverseResidualBias.WeightedSum
public import SigmaModel.Proofs.Grad.ProjectionVariance.Basic
public import SigmaModel.Proofs.Grad.ProjectionOmissions.Bounds

/-!
# Residual covariance and its weighted bound

P2:L3832–3846. Write the residual bias using the covariance with the
history-averaged density, then apply the residual covariance estimate.
-/

public section

open MeasureTheory
open scoped ComplexConjugate
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Hist SigmaModel.Stiff
open SigmaModel.GradProjectionVariance

namespace SigmaModel.DelReverseResidualBias

/-- For the real first argument of the covariance, the test can be centred on its own. -/
theorem integral_mul_centre_eq_cov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {h : Ω → ℝ} {f : Ω → ℂ} (hi : Integrable h μ)
    (hfi : Integrable f μ) {M : ℝ} (hM : ∀ᵐ q ∂μ, ‖f q‖ ≤ M) :
    (∫ q, (h q : ℂ) * (f q - ∫ z, f z ∂μ) ∂μ) = histCov μ (fun q => (h q : ℂ)) f := by
  let c : ℂ := ∫ z, f z ∂μ
  let d : ℝ := ∫ z, h z ∂μ
  have hfc : Integrable (fun q => f q - c) μ := hfi.sub (integrable_const _)
  have hbar : Integrable (fun q => (h q : ℂ) * (f q - c)) μ := by
    refine hi.ofReal.mul_bdd hfc.aestronglyMeasurable (c := M + ‖c‖) ?_
    exact hM.mono fun q hq => (norm_sub_le _ _).trans (add_le_add hq le_rfl)
  unfold histCov
  rw [integral_complex_ofReal]
  change _ = ∫ q, conj ((h q : ℂ) - (d : ℂ)) * (f q - c) ∂μ
  simp only [map_sub, Complex.conj_ofReal, sub_mul]
  rw [integral_sub hbar (hfc.const_mul _), integral_const_mul,
    integral_sub hfi (integrable_const _)]
  simp [c]

variable {g : Grid} [LinearOrder g.TestLabel]

/-- The residual covariance controlled by an exponentially localized first derivative
and a weighted integrated squared derivative of the test. -/
theorem covariance_sq_le (D : ConditionalData g 2) {Sstar : Config g.Y 3 → Config g.X 3}
    {Ctail ctail atail : ℝ} (hb : 0 < D.b)
    (hr : DelResidualControl D Sstar Ctail ctail atail)
    {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T)
    (J G : Config g.X 3 → ℂ) (hJ : Measurable J) (hG : Measurable G)
    (hJs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension J) (ambientChart (chart D.tests.τ)))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart D.tests.τ)))
    {a s u B K : ℝ} (hsa : 2 * s ≤ a) (hsk : 2 * s ≤ atail)
    (hu : 0 ≤ u) (hus : u ≤ s) (hB : 0 ≤ B) (hK : 0 ≤ K) (o : g.Y)
    (hrow : ∀ y, ∑ x, Real.exp (-s * siteDist (g.index x) y) ≤ B)
    (hgrad : ∀ x, Real.sqrt (∫ q, complexSiteSq J q x ∂compactResidual D V) ≤
      K * Real.exp (-a * siteDist o (g.index x))) :
    (D.b * ‖histCov (compactResidual D V) J G‖) ^ 2 ≤
      Ctail ^ 2 * K ^ 2 * B ^ 3 *
        (∑ y, Real.exp (-u * siteDist o (g.index y)) *
          (∫ q, complexSiteSq G q y ∂compactResidual D V)) := by
  let μ := compactResidual D V
  let j (x : g.X) := Real.sqrt (∫ q, complexSiteSq J q x ∂μ)
  let d (y : g.X) := ∫ q, complexSiteSq G q y ∂μ
  have h := (hr.2.2 V hV).2.2 G J hG hJ hGs hJs
  have h0 : 0 ≤ D.b * ‖histCov μ J G‖ := mul_nonneg hb.le (norm_nonneg _)
  have hs := weighted_covariance_sum g.index o hsa hsk hu hus hB hK hrow j d hgrad
    (fun _ => Real.sqrt_nonneg _) (fun y => integral_nonneg fun q => siteSq_nonneg G q y)
  calc
    _ ≤ (Ctail * ∑ x, ∑ y,
        Real.exp (-atail * siteDist (g.index x) (g.index y)) * j x * Real.sqrt (d y)) ^ 2 :=
      pow_le_pow_left₀ h0 h 2
    _ = Ctail ^ 2 * (∑ x, ∑ y,
        Real.exp (-atail * siteDist (g.index x) (g.index y)) * j x * Real.sqrt (d y)) ^ 2 := by ring
    _ ≤ Ctail ^ 2 * (K ^ 2 * B ^ 3 *
        ∑ y, Real.exp (-u * siteDist o (g.index y)) * d y) :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by ring

/-- Apply the weighted covariance bound to a smooth representative of the history-averaged
density. The derivative sum in the second factor is the one controlled by the history-block
gradient estimate. -/
theorem residual_bias_sq_le (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3)
    {Sstar : Config g.Y 3 → Config g.X 3} {Ctail ctail atail : ℝ}
    (hr : DelResidualControl D Sstar Ctail ctail atail) (hb : 1 ≤ D.b)
    {V : Config g.Y 3} (hV : Ecut D.tests.rate V < 8 * D.tests.T)
    (f : Config g.X 3 → ℂ) (h : Config g.X 3 × p.Collection → ℝ)
    (J : Config g.X 3 → ℝ)
    (hJm : Measurable J) (hJi : Integrable J (compactResidual D V))
    (hJs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => (J q : ℂ)))
      (ambientChart (chart D.tests.τ)))
    (hJeq : ∀ᵐ q ∂compactResidual D V, J q = ∫ γ, h (q,γ) ∂p.π ∅ (q,V))
    (hGm : Measurable (fun q => historyMean p f (q,V)))
    (hGs : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun q => historyMean p f (q,V)))
      (ambientChart (chart D.tests.τ)))
    {M : ℝ} (hGM : ∀ᵐ q ∂compactResidual D V, ‖historyMean p f (q,V)‖ ≤ M)
    {a s u B K N : ℝ} (hsa : 2 * s ≤ a) (hsk : 2 * s ≤ atail)
    (hu : 0 ≤ u) (hus : u ≤ s) (hB : 0 ≤ B) (hK : 0 ≤ K) (o : g.Y)
    (hrow : ∀ y, ∑ x, Real.exp (-s * siteDist (g.index x) y) ≤ B)
    (hgrad : ∀ x, Real.sqrt (∫ q, complexSiteSq (fun q => (J q : ℂ)) q x ∂compactResidual D V) ≤
      (D.b * K) * Real.exp (-a * siteDist o (g.index x)))
    (hcost : (∑ y, Real.exp (-u * siteDist o (g.index y)) *
      (∫ q, complexSiteSq (fun q => historyMean p f (q,V)) q y ∂compactResidual D V)) ≤ N) :
    ‖∫ q, DelResidualBias D p f h V q ∂compactResidual D V‖ ^ 2 ≤
      Ctail ^ 2 * K ^ 2 * B ^ 3 * N := by
  let μ := compactResidual D V
  let G (q : Config g.X 3) := historyMean p f (q,V)
  have hprob : IsProbabilityMeasure μ := (hr.2.2 V hV).1
  have hGi : Integrable G μ := Integrable.of_bound hGm.aestronglyMeasurable M hGM
  have he : (∫ q, DelResidualBias D p f h V q ∂μ) =
      ∫ q, (J q : ℂ) * (G q - ∫ z, G z ∂μ) ∂μ := by
    refine integral_congr_ae (hJeq.mono fun q hq => ?_)
    simp [DelResidualBias, projectedTest, ← hq, G, μ]
  rw [he, integral_mul_centre_eq_cov μ hJi hGi hGM]
  have hpos := zero_lt_one.trans_le hb
  have hcov := covariance_sq_le D hpos hr hV
    (fun q => (J q : ℂ)) G hJm.complex_ofReal hGm hJs hGs hsa hsk hu hus hB
    (mul_nonneg hpos.le hK) o hrow hgrad
  have hh := hcov.trans (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ Ctail ^ 2 * (D.b * K) ^ 2 * B ^ 3 by positivity))
  apply (mul_le_mul_iff_right₀ (show 0 < D.b ^ 2 by positivity)).mp
  calc
    D.b ^ 2 * ‖histCov μ (fun q => (J q : ℂ)) G‖ ^ 2 =
          (D.b * ‖histCov μ (fun q => (J q : ℂ)) G‖) ^ 2 := by ring
    _ ≤ Ctail ^ 2 * (D.b * K) ^ 2 * B ^ 3 * N := hh
    _ = D.b ^ 2 * (Ctail ^ 2 * K ^ 2 * B ^ 3 * N) := by ring

/-- A bound on each first jet of a real density gives a bound on its
squared complex site derivative. -/
theorem siteSq_real_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (J : Config X n → ℝ) (q : Config X n) (x : X) {C : ℝ}
    (hJ : ∀ v : Amb n, ‖v‖ ≤ 1 → |jet J q ![x] ![v]| ≤ C) :
    complexSiteSq (fun q => (J q : ℂ)) q x ≤ (n : ℝ) * C ^ 2 := by
  have h0 : normalizedExtension (fun _ : Config X n => (0 : ℝ)) = 0 := by
    funext v
    unfold normalizedExtension
    split_ifs <;> rfl
  unfold complexSiteSq
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  have hz : siteDerivativeSq (fun _ : Config X n => (0 : ℝ)) q x = 0 := by
    unfold siteDerivativeSq derivative
    rw [h0]
    simp
  rw [hz, add_zero]
  unfold siteDerivativeSq
  refine (show (∑ j : Fin n, _) ≤ (∑ _j : Fin n, C ^ 2) from
    Finset.sum_le_sum fun j _ => ?_).trans_eq (by simp)
  let v := Bg.spinProj (q x : Amb n) (EuclideanSpace.single j (1 : ℝ))
  have hv : ‖v‖ ≤ 1 := (GradProjectionOmissions.norm_spinProj_le (q x) _).trans (by simp)
  have he : jet J q ![x] ![v] = derivative J q (Pi.single x v) := by
    unfold jet derivative
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    rfl
  rw [← he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hJ v hv) 2

/-- The corresponding bound after averaging over a probability measure. -/
theorem integrated_siteSq_real_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (μ : Measure (Config X n)) [IsProbabilityMeasure μ]
    (J : Config X n → ℝ) (x : X) {C : ℝ} (hC : 0 ≤ C)
    (hJ : ∀ᵐ q ∂μ, ∀ v : Amb n, ‖v‖ ≤ 1 → |jet J q ![x] ![v]| ≤ C) :
    Real.sqrt (∫ q, complexSiteSq (fun q => (J q : ℂ)) q x ∂μ) ≤ Real.sqrt n * C := by
  have hae := hJ.mono fun q hq => siteSq_real_le J q x hq
  have hint : Integrable (fun q => complexSiteSq (fun q => (J q : ℂ)) q x) μ :=
    Integrable.of_bound (measurable_siteSq _ x).aestronglyMeasurable _ (hae.mono fun q hq => by
      rwa [Real.norm_of_nonneg (siteSq_nonneg _ _ _)])
  have hInt := integral_mono_ae hint (integrable_const ((n : ℝ) * C ^ 2)) hae
  rw [integral_const, probReal_univ, one_smul] at hInt
  exact (Real.sqrt_le_sqrt hInt).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq hC])

end SigmaModel.DelReverseResidualBias
