module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# l.smoothing: the shift of a Gaussian measure (10:118-125)

The translate of the standard Gaussian measure on `ι → ℝ` by `w` has the density
`ρ_w(y) = Π_i exp(w_i y_i - w_i²/2)`, and `∫ (ρ_w - 1)² = exp |w|² - 1`. For the Gaussian measure
`N(0, S)` with `S ≥ c` this gives the density of its translate by `v` with `|w|² ≤ |v|²/c`.
This replaces the paper's differentiation of the density in `s` (10:118-121): the likelihood ratio
of the two endpoints.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace YMFlow.M2.Proofs.Smoothing

/-! ## One dimension -/

/-- The likelihood ratio `exp(w y - w²/2)` of `N(w,1)` with respect to `N(0,1)`. -/
def lr1 (w y : ℝ) : ℝ := Real.exp (w * y - w ^ 2 / 2)

theorem lr1_pos (w y : ℝ) : 0 < lr1 w y := Real.exp_pos _

theorem continuous_lr1 (w : ℝ) : Continuous (lr1 w) := by
  unfold lr1; fun_prop

theorem gaussianReal_shift (w : ℝ) :
    gaussianReal w 1 = (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (lr1 w y) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (continuous_lr1 w).measurable.ennreal_ofReal]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, lr1, NNReal.coe_one, mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_lr1 (w : ℝ) (n : ℕ) :
    Integrable (fun y => lr1 w y ^ n) (gaussianReal 0 1) := by
  have h : (fun y => lr1 w y ^ n) = fun y => Real.exp (-(n * (w ^ 2 / 2))) * Real.exp ((n * w) * y) := by
    funext y
    rw [lr1, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [h]
  exact (integrable_exp_mul_gaussianReal _).const_mul _

theorem integral_lr1_pow (w : ℝ) (n : ℕ) :
    ∫ y, lr1 w y ^ n ∂(gaussianReal 0 1) = Real.exp ((n * (n - 1) / 2 : ℝ) * w ^ 2) := by
  have h : (fun y => lr1 w y ^ n) = fun y => Real.exp (-(n * (w ^ 2 / 2))) * Real.exp ((n * w) * y) := by
    funext y
    rw [lr1, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [h, integral_const_mul]
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (n * w)
  simp only [mgf, id] at hm
  rw [hm, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-! ## Products -/

variable {ι : Type} [Fintype ι]

/-- The standard Gaussian measure on `ι → ℝ`. -/
abbrev gPi (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1

/-- `ρ_w(y) = Π_i exp(w_i y_i - w_i²/2)`. -/
def lrPi (w y : ι → ℝ) : ℝ := ∏ i, lr1 (w i) (y i)

theorem lrPi_pos (w y : ι → ℝ) : 0 < lrPi w y := Finset.prod_pos fun _ _ => lr1_pos _ _

theorem continuous_lrPi (w : ι → ℝ) : Continuous (lrPi w) := by
  unfold lrPi
  exact continuous_finsetProd _ fun i _ => (continuous_lr1 (w i)).comp (continuous_apply i)

theorem lrPi_pow (w y : ι → ℝ) (n : ℕ) : lrPi w y ^ n = ∏ i, lr1 (w i) (y i) ^ n := by
  rw [lrPi, Finset.prod_pow]

theorem integrable_lrPi_pow (w : ι → ℝ) (n : ℕ) : Integrable (fun y => lrPi w y ^ n) (gPi ι) := by
  simp_rw [lrPi_pow]
  exact Integrable.fintype_prod (f := fun i y => lr1 (w i) y ^ n) fun i => integrable_lr1 _ _

theorem integral_lrPi_pow (w : ι → ℝ) (n : ℕ) :
    ∫ y, lrPi w y ^ n ∂(gPi ι) = Real.exp ((n * (n - 1) / 2 : ℝ) * ∑ i, w i ^ 2) := by
  simp_rw [lrPi_pow]
  rw [integral_fintype_prod_eq_prod (f := fun i y => lr1 (w i) y ^ n)]
  simp_rw [integral_lr1_pow]
  rw [← Real.exp_sum, Finset.mul_sum]

/-- The translate of the standard Gaussian measure by `w` has the density `ρ_w`. -/
theorem gPi_shift (w : ι → ℝ) :
    (gPi ι).map (· + w) = (gPi ι).withDensity fun y => ENNReal.ofReal (lrPi w y) := by
  have h1 : (fun y : ι → ℝ => y + w) = fun y i => (fun z => z + w i) (y i) := rfl
  rw [h1, Measure.pi_map_pi fun i => (measurable_add_const (w i)).aemeasurable]
  simp_rw [gaussianReal_map_add_const, zero_add]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have hint : Integrable (fun y : ι → ℝ => ∏ i, lr1 (w i) (y i))
      (Measure.pi fun i => (gaussianReal 0 1).restrict (s i)) :=
    Integrable.fintype_prod (f := fun i y => lr1 (w i) y) fun i =>
      ((integrable_lr1 (w i) 1).restrict).congr (by simp)
  simp only [lrPi]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => (lrPi_pos w y).le),
    integral_fintype_prod_eq_prod (f := fun i y => lr1 (w i) y),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun y => (lr1_pos _ _).le]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_shift (w i), withDensity_apply _ (hs i),
    ofReal_integral_eq_lintegral_ofReal ((integrable_lr1 (w i) 1).restrict.congr (by simp))
      (Filter.Eventually.of_forall fun y => (lr1_pos _ _).le)]

/-- `∫ (ρ_w - 1)² = exp |w|² - 1`. -/
theorem lintegral_lrPi_sub_one_sq (w : ι → ℝ) :
    ∫⁻ y, ENNReal.ofReal ((lrPi w y - 1) ^ 2) ∂(gPi ι) =
      ENNReal.ofReal (Real.exp (∑ i, w i ^ 2) - 1) := by
  have h2 := integrable_lrPi_pow w 2
  have h1 := integrable_lrPi_pow w 1
  have hint : Integrable (fun y => (lrPi w y - 1) ^ 2) (gPi ι) := by
    have : (fun y => (lrPi w y - 1) ^ 2) = fun y => lrPi w y ^ 2 - 2 * lrPi w y ^ 1 + 1 := by
      funext y; ring
    rw [this]
    exact ((h2.sub (h1.const_mul 2)).add (integrable_const 1))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  congr 1
  have : (fun y => (lrPi w y - 1) ^ 2) = fun y => lrPi w y ^ 2 - 2 * lrPi w y ^ 1 + 1 := by
    funext y; ring
  have h3 : Integrable (fun y => lrPi w y ^ 2 - 2 * lrPi w y ^ 1) (gPi ι) := h2.sub (h1.const_mul 2)
  rw [this, integral_add h3 (integrable_const 1), integral_sub h2 (h1.const_mul 2), integral_const_mul,
    integral_lrPi_pow, integral_lrPi_pow]
  norm_num; ring

/-! ## The Gaussian measure `N(0, S)` with `S ≥ c` -/

variable [DecidableEq ι]

/-- `√S` as an operator on `EuclideanSpace ℝ ι`. -/
abbrev sqrtOp (S : Matrix ι ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

theorem norm_sqrtOp_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖sqrtOp S x‖ ^ 2 = ⟪x, toEuclideanCLM (𝕜 := ℝ) S x⟫ := by
  have hT : IsSelfAdjoint (sqrtOp S) := (CFC.sqrt_nonneg S).isSelfAdjoint.map _
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg, real_inner_comm]

theorem mG_eq_map (S : Matrix ι ι ℝ) :
    multivariateGaussian 0 S = (gPi ι).map fun y => sqrtOp S (WithLp.toLp 2 y) := by
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp

/-- **The shift of `N(0, S)`**: for `S ≥ c > 0` and a vector `v` there are a density `ρ ≥ 0` and
`q ≤ |v|²/c` with `E[H(X + v)] = E[ρ(X) H(X)]` for bounded measurable `H` and `E[(ρ - 1)²] = e^q - 1`. -/
theorem gauss_shift {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ x : EuclideanSpace ℝ ι, c * ‖x‖ ^ 2 ≤ ⟪x, toEuclideanCLM (𝕜 := ℝ) S x⟫)
    (v : EuclideanSpace ℝ ι) :
    ∃ (ρ : EuclideanSpace ℝ ι → ℝ) (q : ℝ), Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      Integrable ρ (multivariateGaussian 0 S) ∧ 0 ≤ q ∧ c * q ≤ ‖v‖ ^ 2 ∧
      (∀ H : EuclideanSpace ℝ ι → ℝ, Measurable H →
        ∫ x, H (x + v) ∂(multivariateGaussian 0 S) = ∫ x, ρ x * H x ∂(multivariateGaussian 0 S)) ∧
      ∫⁻ x, ‖ρ x - 1‖ₑ ^ (2 : ℝ) ∂(multivariateGaussian 0 S) = ENNReal.ofReal (Real.exp q - 1) := by
  set T := sqrtOp S with hTdef
  have hn : ∀ x, c * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := fun x => by rw [norm_sqrtOp_sq hS]; exact hlow x
  have hinj : Function.Injective T := by
    intro x y hxy
    have h := hn (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have h0 : ‖x - y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - y‖]
    have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective (f := (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)).1 hinj
  set Te := LinearEquiv.ofBijective (T : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ⟨hinj, hsurj⟩
  have hTe : ∀ z, Te.symm (T z) = z := fun z => Te.symm_apply_apply z
  have hcont : Continuous Te.symm := LinearMap.continuous_of_finiteDimensional Te.symm.toLinearMap
  obtain ⟨x0, hx0⟩ := hsurj v
  set w : ι → ℝ := WithLp.ofLp x0
  set U : (ι → ℝ) → EuclideanSpace ℝ ι := fun y => T (WithLp.toLp 2 y)
  have hU : Measurable U := by fun_prop
  set ρ : EuclideanSpace ℝ ι → ℝ := fun x => lrPi w (WithLp.ofLp (Te.symm x))
  have hρm : Measurable ρ :=
    ((continuous_lrPi w).comp ((PiLp.continuous_ofLp 2 _).comp hcont)).measurable
  have hρU : ∀ y, ρ (U y) = lrPi w y := fun y => by simp only [ρ, U, hTe]
  have hNmap : multivariateGaussian 0 S = (gPi ι).map U := mG_eq_map S
  refine ⟨ρ, ∑ i, w i ^ 2, hρm, fun x => (lrPi_pos _ _).le, ?_, by positivity, ?_, ?_, ?_⟩
  · rw [hNmap, integrable_map_measure hρm.aestronglyMeasurable hU.aemeasurable]
    have : ρ ∘ U = fun y => lrPi w y ^ 1 := funext fun y => by simp [hρU]
    rw [this]; exact integrable_lrPi_pow w 1
  · have : ∑ i, w i ^ 2 = ‖x0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w]
    rw [this, ← hx0]; exact hn x0
  · intro H hH
    rw [hNmap, integral_map (f := fun x => H (x + v)) hU.aemeasurable
        (hH.comp (measurable_add_const v)).aestronglyMeasurable,
      integral_map (f := fun x => ρ x * H x) hU.aemeasurable (hρm.mul hH).aestronglyMeasurable]
    have hshift : ∀ y, U y + v = U (y + w) := fun y => by
      simp only [U, ← hx0, ← map_add]
      congr 1
    simp_rw [hshift, hρU]
    have h1 : (fun y => H (U (y + w))) = fun y => (H ∘ U) (y + w) := rfl
    rw [h1, ← integral_map (measurable_add_const w).aemeasurable
      (hH.comp hU).aestronglyMeasurable, gPi_shift,
      integral_withDensity_eq_integral_toReal_smul (continuous_lrPi w).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [ENNReal.toReal_ofReal (lrPi_pos w y).le]
  · rw [hNmap, lintegral_map ((hρm.sub_const 1).enorm.pow_const _) hU]
    simp_rw [hρU, ← lintegral_lrPi_sub_one_sq w]
    refine lintegral_congr fun y => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    norm_cast
    exact sq_abs _

/-- The difference of the expectations of `H` and its translate, against `|ρ - 1|`. -/
theorem enorm_shift_sub_le {S : Matrix ι ι ℝ} {ρ : EuclideanSpace ℝ ι → ℝ} {v : EuclideanSpace ℝ ι}
    (hρi : Integrable ρ (multivariateGaussian 0 S))
    (hshift : ∀ H : EuclideanSpace ℝ ι → ℝ, Measurable H →
      ∫ x, H (x + v) ∂(multivariateGaussian 0 S) = ∫ x, ρ x * H x ∂(multivariateGaussian 0 S))
    {H : EuclideanSpace ℝ ι → ℝ} (hH : Measurable H) {M : ℝ} (hM : ∀ x, |H x| ≤ M) :
    ‖(∫ x, H (x + v) ∂(multivariateGaussian 0 S)) - ∫ x, H x ∂(multivariateGaussian 0 S)‖ₑ ≤
      ∫⁻ x, ‖H x‖ₑ * ‖ρ x - 1‖ₑ ∂(multivariateGaussian 0 S) := by
  have hHi : Integrable H (multivariateGaussian 0 S) :=
    Integrable.of_bound hH.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hM x)
  have hρH : Integrable (fun x => ρ x * H x) (multivariateGaussian 0 S) :=
    Integrable.mul_of_top_left hρi (memLp_top_of_bound hH.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM x))
  rw [hshift H hH, ← integral_sub hρH hHi]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
  rw [show ρ x * H x - H x = H x * (ρ x - 1) by ring, enorm_mul]

end YMFlow.M2.Proofs.Smoothing
