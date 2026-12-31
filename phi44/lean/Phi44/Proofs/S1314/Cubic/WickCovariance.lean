module

public import Phi44.Proofs.S1314.Cubic.WickContractions

/-!
# Covariance of two symmetric cubic Wick tensors

Three applications of the covariance-weighted Gaussian adjoint
give the three covariance factors and the factor of six in line 4853.
-/

open Matrix MeasureTheory Finset
open scoped Matrix ENNReal ContDiff

namespace Phi44.Proofs

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem partial_smooth (F : (X → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (i : X) :
    ContDiff ℝ ∞ (sitePartial i F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [DecidableEq X] in
private theorem integrate_growth {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    (hmom : ∀ i : X, ∀ n : ℕ, MemLp (fun φ => φ i) n μ)
    {F : (X → ℝ) → ℝ} (hF : Continuous F) {n : ℕ} (hFn : CubicGrowth F n) :
    Integrable F μ := (cubic_growth_memLp hmom hF hFn).re.integrable (by norm_num)

private theorem pair_raise (C : Matrix X X ℝ) (hC : C.PosDef)
    (F G : (X → ℝ) → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {n m n' m' : ℕ} (hFn : CubicGrowth F n) (hGm : CubicGrowth G m)
    (hFn' : ∀ j, CubicGrowth (sitePartial j F) n') (hGm' : ∀ j, CubicGrowth (sitePartial j G) m')
    (i : X) :
    let μ := gibbsLaw (cubicQuadratic C⁻¹)
    (∫ φ, cubicWickRaise C i F φ * G φ ∂μ) =
      ∑ j, C i j * ∫ φ, F φ * sitePartial j G φ ∂μ := by
  intro μ
  have : IsProbabilityMeasure μ := (cubic_gaussian_gibbs C hC).1.isProbabilityMeasure
  have hmom : ∀ i : X, ∀ n : ℕ, MemLp (fun φ => φ i) n μ := cubic_gaussian_gibbs_all_moments C hC
  have h₁ (j : X) : Integrable (fun φ => sitePartial j F φ * G φ) μ :=
    integrate_growth hmom ((partial_smooth F hF j).continuous.mul hG.continuous)
      (cubic_growth_mul (hFn' j) hGm)
  have h₂ (j : X) : Integrable (fun φ => F φ * sitePartial j G φ) μ :=
    integrate_growth hmom (hF.continuous.mul (partial_smooth G hG j).continuous)
      (cubic_growth_mul hFn (hGm' j))
  have h₃ (j : X) : Integrable (fun φ => φ j * F φ * G φ) μ :=
    integrate_growth hmom (((continuous_apply j).mul hF.continuous).mul hG.continuous)
      (cubic_growth_mul (cubic_growth_mul (cubic_growth_coord j) hFn) hGm)
  have hd (j : X) : MemLp (fun φ => (sitePartial j (fun ψ => F ψ * G ψ) φ : ℂ)) 2 μ := by
    have hc₁ := cubic_growth_memLp hmom ((partial_smooth F hF j).continuous.mul hG.continuous)
      (cubic_growth_mul (hFn' j) hGm)
    have hc₂ := cubic_growth_memLp hmom (hF.continuous.mul (partial_smooth G hG j).continuous)
      (cubic_growth_mul hFn (hGm' j))
    simp_rw [cubic_partial_product_real (hF.differentiable (by simp)) (hG.differentiable (by simp)),
      Complex.ofReal_add]
    exact hc₁.add hc₂
  rw [cubic_gaussian_raise_adjoint C hC F G hF hG
    (cubic_growth_memLp hmom (hF.continuous.mul hG.continuous) (cubic_growth_mul hFn hGm)).re
    hd h₁ h₂ h₃]
  have he (φ : X → ℝ) : F φ * cubicCovGradient C i G φ = ∑ j, C i j * (F φ * sitePartial j G φ) := by
    unfold cubicCovGradient
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (h₂ j).const_mul _)]
  simp only [integral_const_mul]

omit [DecidableEq X] in
private theorem coordinateWick_growth (C : Matrix X X ℝ) (j k : X) :
    CubicGrowth (fun φ => φ j * φ k - C j k) 2 :=
  cubic_growth_sub (cubic_growth_mul (cubic_growth_coord j) (cubic_growth_coord k))
    (cubic_growth_mono (cubic_growth_const (C j k)) (by omega))

private theorem coordinateWick_diff_growth (C : Matrix X X ℝ) (j k x : X) :
    CubicGrowth (sitePartial x (fun φ => φ j * φ k - C j k)) 1 := by
  have he (φ : X → ℝ) : sitePartial x (fun ψ => ψ j * ψ k - C j k) φ =
      (if j = x then 1 else 0) * φ k - (-(if k = x then 1 else 0)) * φ j := by
    have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) j).hasFDerivAt (x := φ)
    have hk := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => ℝ) k).hasFDerivAt (x := φ)
    have hd := ((hj.mul hk).sub_const (C j k)).fderiv
    unfold sitePartial
    rw [show fderiv ℝ (fun ψ : X → ℝ => ψ j * ψ k - C j k) φ = _ from hd]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.single_apply]
    ring
  rw [funext he]
  exact cubic_growth_sub (cubic_growth_scale _ (cubic_growth_coord k)) (cubic_growth_scale _ (cubic_growth_coord j))

/-- The covariance of a coordinate Wick cube against a symmetric Wick
tensor is the tensor contraction against the corresponding covariance rows. -/
public theorem cubic_wick_three_pair_tensor (C : Matrix X X ℝ) (hC : C.PosDef)
    (K : X × X × X → ℝ)
    (h₁ : ∀ i j k, K (j, i, k) = K (i, j, k)) (h₂ : ∀ i j k, K (i, k, j) = K (i, j, k))
    (i j k : X) :
    (∫ φ, wickProduct (fun x y => C x y) 3 ![i, j, k] φ * cubicWickTensor C K φ
      ∂gibbsLaw (cubicQuadratic C⁻¹)) =
      ∑ x, C i x * ∑ y, C j y * ∑ z, C k z * (6 * K (x, y, z)) := by
  let μ := gibbsLaw (cubicQuadratic C⁻¹)
  have : IsProbabilityMeasure μ := (cubic_gaussian_gibbs C hC).1.isProbabilityMeasure
  let G := cubicWickTensor C K
  let G₁ (x : X) := sitePartial x G
  let G₂ (x y : X) := sitePartial y (G₁ x)
  let W₂ (φ : X → ℝ) := φ j * φ k - C j k
  have hG : ContDiff ℝ ∞ G := cubic_wickTensor_contDiff C K
  have hG₁ (x : X) : ContDiff ℝ ∞ (G₁ x) := partial_smooth G hG x
  have hG₂ (x y : X) : ContDiff ℝ ∞ (G₂ x y) := partial_smooth (G₁ x) (hG₁ x) y
  have hg (x y z : X) : sitePartial z (G₂ x y) = fun _ => 6 * K (x, y, z) :=
    funext (cubic_wickTensor_third_entry C K h₁ h₂ x y z)
  have hW₂ : ContDiff ℝ ∞ W₂ := by dsimp [W₂]; fun_prop
  have hs : C.IsSymm := by
    unfold Matrix.IsSymm
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.isHermitian.eq
  change (∫ φ, wickProduct (fun x y => C x y) 3 ![i, j, k] φ * G φ ∂μ) = _
  have hw (φ : X → ℝ) : wickProduct (fun x y => C x y) 3 ![i, j, k] φ =
      cubicWickRaise C i W₂ φ := (cubic_wick_raise_powers C hs i j k φ).2.2.symm
  simp_rw [hw]
  rw [pair_raise C hC W₂ G hW₂ hG (coordinateWick_growth C j k) (cubic_growth_wickTensor C K)
    (coordinateWick_diff_growth C j k) (cubic_growth_wickDerivative C K h₁ h₂) i]
  refine sum_congr rfl fun x _ => congrArg (C i x * ·) ?_
  have hw₂ (φ : X → ℝ) : W₂ φ = cubicWickRaise C j (fun ψ => ψ k) φ :=
    (cubic_wick_raise_powers C hs j k k φ).2.1.symm
  simp_rw [hw₂]
  rw [pair_raise C hC (fun ψ => ψ k) (G₁ x) (by fun_prop) (hG₁ x)
    (cubic_growth_coord k) (cubic_growth_wickDerivative C K h₁ h₂ x)
    (fun z => by rw [funext (cubic_coordinate_partial k z)]; exact cubic_growth_const _) (cubic_growth_wickSecond C K h₁ h₂ x) j]
  refine sum_congr rfl fun y _ => congrArg (C j y * ·) ?_
  have hk (φ : X → ℝ) : φ k = cubicWickRaise C k (fun _ => 1) φ :=
    (cubic_wick_raise_powers C hs k k k φ).1.symm
  simp_rw [hk]
  rw [pair_raise C hC (fun _ => 1) (G₂ x y) contDiff_const (hG₂ x y)
    (cubic_growth_const 1) (cubic_growth_wickSecond C K h₁ h₂ x y)
    (fun z => by rw [show sitePartial z (fun _ : X → ℝ => (1 : ℝ)) = fun _ => 0 by ext; simp [sitePartial]]
                 exact cubic_growth_const 0)
    (fun z => by rw [hg x y z]; exact cubic_growth_const _) k]
  simp [hg, μ]

end Phi44.Proofs
