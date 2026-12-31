module

public import SigmaModel.Statements.Bg.Sphere.Moments
public import SigmaModel.Proofs.Bg.Gauss2.Wick.Step
import SigmaModel.Proofs.Bg.Gauss.Measure.Density
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Gaussian radial decomposition for the sphere moments at L7811 and L6493 -/

public section

open Set MeasureTheory Matrix
open scoped ENNReal

namespace SigmaModel.Bg.SphereMomentProof

noncomputable section

private def gaussianWeight (n : ℕ) (r : ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-r ^ 2 / 2)

private theorem gaussianWeight_nonneg (n : ℕ) (r : ℝ) : 0 ≤ gaussianWeight n r := by
  unfold gaussianWeight
  positivity

private theorem integral_gaussianCoords {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Amb n → E) :
    (∫ x, f (WithLp.toLp 2 x) ∂gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ∫ x, gaussianWeight n ‖x‖ • f x := by
  rw [GaussianDensity.proof 0 _ Matrix.PosDef.one]
  have hweight (x : Fin n → ℝ) :
      (Real.sqrt (1 : Matrix (Fin n) (Fin n) ℝ).det *
        (2 * Real.pi) ^ ((Fintype.card (Fin n) : ℝ) / 2))⁻¹ *
        Real.exp (-((x - 0) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ)⁻¹ *ᵥ (x - 0))) / 2) =
        gaussianWeight n ‖WithLp.toLp 2 x‖ := by
    rw [gaussianWeight, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, pow_two]
  simp_rw [hweight]
  rw [show (fun x : Fin n → ℝ => ENNReal.ofReal (gaussianWeight n ‖WithLp.toLp 2 x‖)) =
      fun x => ((gaussianWeight n ‖WithLp.toLp 2 x‖).toNNReal : ℝ≥0∞) from rfl,
    integral_withDensity_eq_integral_smul]
  · simp only [NNReal.smul_def, Real.coe_toNNReal _ (gaussianWeight_nonneg _ _)]
    exact (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
      (fun x => gaussianWeight n ‖x‖ • f x)
  · unfold gaussianWeight
    exact (show Continuous (fun x : Fin n → ℝ =>
      ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ * Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2))
      by fun_prop).measurable.real_toNNReal

private def radialIntegral (n m : ℕ) : ℝ :=
  ∫ r in Ioi (0 : ℝ), r ^ (n - 1 + m) * Real.exp (-(1 / 2 : ℝ) * r ^ 2)

private theorem radialIntegral_gamma {n : ℕ} (hn : 0 < n) (m : ℕ) :
    radialIntegral n m =
      (1 / 2 : ℝ) ^ (-((n : ℝ) + m) / 2) * (1 / 2) * Real.Gamma (((n : ℝ) + m) / 2) := by
  unfold radialIntegral
  simp_rw [← Real.rpow_natCast]
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < (2 : ℕ))
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg (n - 1 + m))) (by norm_num)]
  rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have he : (n : ℝ) - 1 + m + 1 = (n : ℝ) + m := by ring
  simp only [he, Nat.cast_ofNat]

private theorem radialIntegral_even {n : ℕ} (hn : 0 < n) (k : ℕ) :
    radialIntegral n (2 * k) = sphereMomentDenom n k * radialIntegral n 0 := by
  induction k with
  | zero => simp [sphereMomentDenom]
  | succ k ih =>
    have hstep : radialIntegral n (2 * (k + 1)) =
        ((n : ℝ) + 2 * k) * radialIntegral n (2 * k) := by
      rw [radialIntegral_gamma hn, radialIntegral_gamma hn]
      push_cast
      have he : ((n : ℝ) + 2 * (k + 1)) / 2 = ((n : ℝ) + 2 * k) / 2 + 1 := by ring
      rw [show -((n : ℝ) + 2 * (k + 1)) / 2 = -((n : ℝ) + 2 * k) / 2 + (-1) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_neg_one, he,
        Real.Gamma_add_one (by positivity : ((n : ℝ) + 2 * k) / 2 ≠ 0)]
      ring
    have hd : sphereMomentDenom n (k + 1) = sphereMomentDenom n k * ((n : ℝ) + 2 * k) :=
      Finset.prod_range_succ _ _
    rw [hstep, ih, hd]
    ring

private theorem integral_radius (n m : ℕ) :
    (∫ r : Ioi (0 : ℝ), gaussianWeight n r.1 * r.1 ^ m ∂Measure.volumeIoiPow (n - 1)) =
      ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ * radialIntegral n m := by
  let g (r : ℝ) := gaussianWeight n r * r ^ m
  change (∫ r : Ioi (0 : ℝ), g r.1 ∂Measure.volumeIoiPow (n - 1)) = _
  unfold Measure.volumeIoiPow
  change (∫ r : Ioi (0 : ℝ), g r.1 ∂(volume.comap Subtype.val).withDensity
    (fun r => ((r.1 ^ (n - 1)).toNNReal : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul
    (f := fun r : Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ (n - 1)))
    ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun r => Real.toNNReal (r ^ (n - 1)) • g r),
    radialIntegral, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), pow_add]
  simp only [g, gaussianWeight]
  rw [show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
  ring

private theorem integral_polar {n : ℕ} (hn : 0 < n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) (f : Amb n → E)
    (hf : ∀ (r : ℝ) (q : Sph n), 0 < r → f (r • q.1) = r ^ m • f q.1) :
    (∫ x, f (WithLp.toLp 2 x) ∂gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
      (∫ r : Ioi (0 : ℝ), gaussianWeight n r.1 * r.1 ^ m ∂Measure.volumeIoiPow (n - 1)) •
        ∫ q : Sph n, f q.1 ∂(volume : Measure (Amb n)).toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Amb n) := inferInstance
  let μ : Measure (Amb n) := volume
  let e := homeomorphUnitSphereProd (Amb n)
  let F (x : Amb n) := gaussianWeight n ‖x‖ • f x
  let G (p : Sph n × Ioi (0 : ℝ)) := F (p.2.1 • p.1.1)
  have hp := μ.measurePreserving_homeomorphUnitSphereProd
  have hn' : Module.finrank ℝ (Amb n) = n := by simp
  rw [hn'] at hp
  have hF : (∫ x, F x ∂μ) =
      ∫ x : ({0}ᶜ : Set (Amb n)), F x.1 ∂μ.comap Subtype.val := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  rw [integral_gaussianCoords]
  change (∫ x, F x ∂μ) = _
  rw [hF, ← show (∫ x : ({0}ᶜ : Set (Amb n)), G (e x) ∂μ.comap Subtype.val) =
      ∫ x : ({0}ᶜ : Set (Amb n)), F x.1 ∂μ.comap Subtype.val from by
    congr 1
    funext x
    change F (e.symm (e x)).1 = _
    rw [e.symm_apply_apply], hp.integral_comp e.measurableEmbedding G]
  have hg (p : Sph n × Ioi (0 : ℝ)) : G p =
      (gaussianWeight n p.2.1 * p.2.1 ^ m) • f p.1.1 := by
    have hq : ‖p.1.1‖ = 1 := by simp
    simp only [G, F, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2.out, hq, mul_one]
    rw [hf _ _ p.2.2.out, smul_smul]
  simp_rw [hg]
  exact (integral_prod_swap (fun p : Ioi (0 : ℝ) × Sph n =>
      (gaussianWeight n p.1.1 * p.1.1 ^ m) • f p.2.1)).trans
    (integral_prod_smul (𝕜 := ℝ) (fun r : Ioi (0 : ℝ) => gaussianWeight n r.1 * r.1 ^ m)
      (fun q : Sph n => f q.1))

/-- Gaussian integration of a homogeneous function of degree (2k) multiplies the
corresponding spherical integral by the (2k)-th radial moment. -/
theorem integral_even_homogeneous {n : ℕ} (hn : 0 < n) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (f : Amb n → E)
    (hf : ∀ (r : ℝ) (q : Sph n), 0 < r → f (r • q.1) = r ^ (2 * k) • f q.1) :
    (∫ x, f (WithLp.toLp 2 x) ∂gaussianCoords 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
      sphereMomentDenom n k • ∫ q : Sph n, f q.1 ∂sphUnif n := by
  let σ := (volume : Measure (Amb n)).toSphere
  let c := ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹
  have hm : (c * radialIntegral n 0) * (σ Set.univ).toReal = 1 := by
    have h := integral_polar hn 0 (fun _ => (1 : ℝ)) (by simp)
    rw [integral_radius] at h
    simpa [σ, c, measureReal_def] using h.symm
  have hσ := sphere_measure_ne_zero hn
  have hreal : (σ Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hσ, measure_ne_top _ _⟩
  have hc : c * radialIntegral n 0 = ((σ Set.univ)⁻¹).toReal := by
    rw [ENNReal.toReal_inv, ← one_div]
    exact (eq_div_iff hreal).mpr hm
  rw [integral_polar hn _ f hf, integral_radius, radialIntegral_even hn,
    show ((2 * Real.pi) ^ ((n : ℝ) / 2))⁻¹ * (sphereMomentDenom n k * radialIntegral n 0) =
      sphereMomentDenom n k * (c * radialIntegral n 0) by dsimp [c]; ring, hc, mul_smul]
  unfold sphUnif normalize
  rw [integral_smul_measure]

end

end SigmaModel.Bg.SphereMomentProof
