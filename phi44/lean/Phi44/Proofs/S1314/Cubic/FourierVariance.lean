module

public import Phi44.Proofs.S1314.Cubic.WickCovariance
public import Phi44.Proofs.S1314.Cubic.FourierResolvent

/-!
# Gaussian variance through the tensor Fourier transform

The covariance of three Wick legs is the triple covariance matrix.
Parseval evaluates the resulting quadratic form on the torus.
-/

open Matrix MeasureTheory Finset Complex
open scoped Matrix ENNReal ComplexConjugate Kronecker

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

@[expose] public noncomputable def cubicTensorCovariance (C : Matrix X X ℝ) :
    Matrix (X × X × X) (X × X × X) ℝ :=
  Matrix.of fun p q => C p.1 q.1 * (C p.2.1 q.2.1 * C p.2.2 q.2.2)

omit [Fintype X] [DecidableEq X] in
private theorem cubic_tensorCovariance_symm {C : Matrix X X ℝ} (hC : C.IsSymm) :
    (cubicTensorCovariance C).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cubicTensorCovariance, Matrix.of_apply]
  rw [hC.apply j.1 i.1, hC.apply j.2.1 i.2.1, hC.apply j.2.2 i.2.2]

omit [DecidableEq X] in
private theorem coordinate_growth_three (C : Matrix X X ℝ) (i j k : X) :
    CubicGrowth (wickProduct (fun x y => C x y) 3 ![i, j, k]) 3 := by
  rw [funext (cubic_wick_three C i j k)]
  exact cubic_growth_sub
    (cubic_growth_sub
      (cubic_growth_sub (cubic_growth_mul (cubic_growth_mul (cubic_growth_coord i) (cubic_growth_coord j))
        (cubic_growth_coord k))
        (cubic_growth_mono (cubic_growth_scale _ (cubic_growth_coord k)) (by decide)))
      (cubic_growth_mono (cubic_growth_scale _ (cubic_growth_coord j)) (by decide)))
    (cubic_growth_mono (cubic_growth_scale _ (cubic_growth_coord i)) (by decide))

/-- The covariance contraction for a symmetric cubic Wick polynomial
has the factor six. -/
public theorem cubic_wickTensor_norm_sq (C : Matrix X X ℝ) (hC : C.PosDef)
    (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k)) :
    let μ := gibbsLaw (cubicQuadratic C⁻¹)
    (sqNorm μ (fun φ => (cubicWickTensor C K φ : ℂ))).toReal =
      6 * ∑ x, K x * (cubicTensorCovariance C *ᵥ K) x := by
  intro μ
  have : IsProbabilityMeasure μ := (cubic_gaussian_gibbs C hC).1.isProbabilityMeasure
  let F := cubicWickTensor C K
  let W (p : X × X × X) := wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2]
  have hF := cubic_growth_memLp (μ := μ) (cubic_gaussian_gibbs_all_moments C hC)
    (cubic_wickTensor_contDiff C K).continuous (cubic_growth_wickTensor C K)
  have hW (p : X × X × X) : MemLp (fun φ => (W p φ : ℂ)) 2 μ := by
    have hc : Continuous (W p) := by
      change Continuous (wickProduct (fun x y => C x y) 3 ![p.1, p.2.1, p.2.2])
      rw [funext (cubic_wick_three C p.1 p.2.1 p.2.2)]
      fun_prop
    exact cubic_growth_memLp (cubic_gaussian_gibbs_all_moments C hC) hc
      (coordinate_growth_three C p.1 p.2.1 p.2.2)
  have hFF : Integrable (fun φ => (F φ) ^ 2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  change (∫⁻ φ, ‖(F φ : ℂ)‖ₑ ^ 2 ∂μ).toReal = _
  have he (φ : X → ℝ) : ‖(F φ : ℂ)‖ₑ ^ 2 = ENNReal.ofReal ((F φ) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun φ => sq_nonneg (F φ)) hFF.aestronglyMeasurable]
  have hf (φ : X → ℝ) : F φ ^ 2 = ∑ p, K p * (W p φ * F φ) := by
    rw [pow_two]
    change (∑ p, K p * W p φ) * F φ = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hf]
  have hi (p : X × X × X) : Integrable (fun φ => K p * (W p φ * F φ)) μ := by
    have hh := ((hW p).re.integrable_mul hF.re).const_mul (K p)
    simpa only [Complex.ofReal_re, RCLike.re_to_complex, Pi.mul_apply, F] using hh
  rw [integral_finsetSum _ (fun p _ => hi p)]
  have hp (p : X × X × X) : (∫ φ, W p φ * F φ ∂μ) =
      ∑ x, C p.1 x * ∑ y, C p.2.1 y * ∑ z, C p.2.2 z * (6 * K (x, y, z)) :=
    cubic_wick_three_pair_tensor C hC K h₁ h₂ p.1 p.2.1 p.2.2
  simp only [integral_const_mul, hp, cubicTensorCovariance,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {N : ℕ} [NeZero N]

private theorem cubic_tensorCovariance_wave (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (eig : TorusSite N → ℝ)
    (he : ∀ p x, ∑ y, (C x y : ℂ) * formWave p y = (eig p : ℂ) * formWave p x)
    (p x : TorusSite N × TorusSite N × TorusSite N) :
    (∑ y, (cubicTensorCovariance C x y : ℂ) * cubicTensorWave p y) =
      ((eig p.1 * eig p.2.1 * eig p.2.2 : ℝ) : ℂ) * cubicTensorWave p x := by
  simp only [cubicTensorCovariance, Matrix.of_apply, Fintype.sum_prod_type, Complex.ofReal_mul, cubicTensorWave]
  have hh (i j k : TorusSite N) :
      ((C x.1 i : ℂ) * ((C x.2.1 j : ℂ) * (C x.2.2 k : ℂ))) *
        (formWave p.1 i * formWave p.2.1 j * formWave p.2.2 k) =
        ((C x.1 i : ℂ) * formWave p.1 i) *
        (((C x.2.1 j : ℂ) * formWave p.2.1 j) * ((C x.2.2 k : ℂ) * formWave p.2.2 k)) := by ring
  simp_rw [hh, ← mul_sum, ← sum_mul, he]
  ring

/-- Parseval evaluates the triple covariance contraction at the
unscaled torus Fourier coefficients. -/
public theorem cubic_wickTensor_fourier_norm (C : Matrix (TorusSite N) (TorusSite N) ℝ)
    (hC : C.PosDef) (eig : TorusSite N → ℝ)
    (he : ∀ p x, ∑ y, (C x y : ℂ) * formWave p y = (eig p : ℂ) * formWave p x)
    (K : TorusSite N × TorusSite N × TorusSite N → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k)) :
    let μ := gibbsLaw (cubicQuadratic C⁻¹)
    (sqNorm μ (fun φ => (cubicWickTensor C K φ : ℂ))).toReal =
      (6 / (N : ℝ) ^ 12) * ∑ p : TorusSite N × TorusSite N × TorusSite N,
        eig p.1 * eig p.2.1 * eig p.2.2 * ‖cubicTensorTransform (fun x => (K x : ℂ)) p‖ ^ 2 := by
  intro μ
  rw [cubic_wickTensor_norm_sq C hC K h₁ h₂]
  have hs : C.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian.eq
  let f (x : TorusSite N × TorusSite N × TorusSite N) := (K x : ℂ)
  let g (x : TorusSite N × TorusSite N × TorusSite N) := ((cubicTensorCovariance C *ᵥ K) x : ℂ)
  let c (p : TorusSite N × TorusSite N × TorusSite N) := eig p.1 * eig p.2.1 * eig p.2.2
  have hg (p : TorusSite N × TorusSite N × TorusSite N) :
      cubicTensorTransform g p = (c p : ℂ) * cubicTensorTransform f p :=
    cubic_tensorTransform_mulVec (cubic_tensorCovariance_symm hs) K p (cubic_tensorCovariance_wave C eig he p)
  have hf (p : TorusSite N × TorusSite N × TorusSite N) :
      conj (cubicTensorTransform f p) * ((c p : ℂ) * cubicTensorTransform f p) =
        (c p * ‖cubicTensorTransform f p‖ ^ 2 : ℝ) := by
    rw [mul_left_comm, mul_comm (conj (cubicTensorTransform f p)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    dsimp only [c]
    push_cast
    ring
  have hh := cubic_tensorFourier_parseval f g
  simp only [hg, hf, g, f, conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_inv] at hh
  rw [Complex.ofReal_inj] at hh
  rw [hh]
  ring

end Phi44.Proofs
