module

public import Phi44Eps.Defs.S1112.SignedMeasures
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Phi44Eps.Proofs.S10.Calculus.Signed

/-!
# Calculus of finite signed measures on `ℝ³`

Paper `paper/phi44eps.tex`, lines 4284–4294. The total variation `tv μ` is the paper's `‖μ‖` as a real number. A signed measure is `SineFree` if the integrals of `sin(q·x)` vanish; this holds for even measures, and it is all
that is needed of the symmetry: the transform of a convolution is the product of the transforms.
-/

public section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace Phi44Eps.Proofs.CovFlow

section General

variable {X : Type*} [MeasurableSpace X]

/-- The total variation `‖μ‖` as a real number. -/
@[expose] noncomputable def tv (μ : SignedMeasure X) : ℝ := μ.variation.real Set.univ

theorem finite_variation (μ : SignedMeasure X) : IsFiniteMeasure μ.variation := KernelNorm.isFiniteMeasure_variation μ

theorem tv_nonneg (μ : SignedMeasure X) : 0 ≤ tv μ := measureReal_nonneg

theorem ofReal_tv (μ : SignedMeasure X) : ENNReal.ofReal (tv μ) = μ.variation Set.univ := by
  have := finite_variation μ
  exact ofReal_measureReal

theorem tv_le_of_le {μ : SignedMeasure X} {M : ℝ} (hM : 0 ≤ M) (h : μ.variation Set.univ ≤ ENNReal.ofReal M) : tv μ ≤ M :=
  ENNReal.toReal_le_of_le_ofReal hM h

theorem tv_add_le (μ ν : SignedMeasure X) : tv (μ + ν) ≤ tv μ + tv ν := by
  refine tv_le_of_le (add_nonneg (tv_nonneg _) (tv_nonneg _)) ?_
  rw [ENNReal.ofReal_add (tv_nonneg _) (tv_nonneg _), ofReal_tv, ofReal_tv]
  exact VectorMeasure.variation_add_le _

theorem tv_sub_le (μ ν : SignedMeasure X) : tv (μ - ν) ≤ tv μ + tv ν := by
  refine tv_le_of_le (add_nonneg (tv_nonneg _) (tv_nonneg _)) ?_
  rw [ENNReal.ofReal_add (tv_nonneg _) (tv_nonneg _), ofReal_tv, ofReal_tv]
  exact VectorMeasure.variation_sub_le _

theorem tv_smul (c : ℝ) (μ : SignedMeasure X) : tv (c • μ) = |c| * tv μ := by
  rw [tv, VectorMeasure.variation_smul, tv, measureReal_def, Measure.smul_apply]
  simp [measureReal_def, ENNReal.toReal_mul]

theorem tv_signedDiff_le (α β : Measure X) [h1 : IsFiniteMeasure α] [h2 : IsFiniteMeasure β] : tv (signedDiff α β) ≤ α.real Set.univ + β.real Set.univ := by
  refine tv_le_of_le (by positivity) ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ofReal_measureReal, ofReal_measureReal, signedDiff, dite_eq_left ⟨h1, h2⟩]
  refine (VectorMeasure.variation_sub_le _).trans ?_
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure, Measure.add_apply]

theorem tv_map_le {Y : Type*} [MeasurableSpace Y] {φ : X → Y} (hφ : Measurable φ) (μ : SignedMeasure X) : tv (μ.map φ) ≤ tv μ := by
  refine tv_le_of_le (tv_nonneg _) ((VectorMeasure.variation_map_le Set.univ).trans ?_)
  rw [Measure.map_apply hφ MeasurableSet.univ, Set.preimage_univ, ofReal_tv]

theorem tv_dirac_le [MeasurableSingletonClass X] (x : X) : tv (VectorMeasure.dirac x (1 : ℝ)) ≤ 1 := by
  refine tv_le_of_le zero_le_one ((VectorMeasure.variation_apply_le_of_forall_enorm_le (m := Measure.dirac x) MeasurableSet.univ fun E hE _ => ?_).trans (by simp))
  by_cases h : x ∈ E <;> simp [VectorMeasure.dirac_apply_of_mem, VectorMeasure.dirac_apply_of_notMem, h, hE]

/-- A bounded function with a measurable version is integrable. -/
theorem vintegrable (μ : SignedMeasure X) {f : X → ℝ} (hf : AEStronglyMeasurable f μ.variation) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f μ.variation := by
  have := finite_variation μ
  exact .of_bound hf M (.of_forall hM)

theorem abs_vintegral_le (μ : SignedMeasure X) {f : X → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |f x| ≤ M) : |∫ᵛ x, f x ∂•μ| ≤ M * tv μ := by
  have h : ‖∫ᵛ x, f x ∂•μ‖ₑ ≤ ENNReal.ofReal (M * tv μ) := by
    refine (KernelNorm.enorm_integral_le μ f).trans ((lintegral_mono (g := fun _ => ENNReal.ofReal M) fun x => ?_).trans_eq ?_)
    · rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hM x)
    · rw [lintegral_const, ENNReal.ofReal_mul hM0, ofReal_tv]
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (tv_nonneg _))).1 h

theorem vintegral_add_measure (μ ν : SignedMeasure X) {f : X → ℝ} (h1 : Integrable f μ.variation) (h2 : Integrable f ν.variation) :
    ∫ᵛ x, f x ∂•(μ + ν) = ∫ᵛ x, f x ∂•μ + ∫ᵛ x, f x ∂•ν := VectorMeasure.integral_add_vectorMeasure h1 h2

theorem vintegral_sub_measure (μ ν : SignedMeasure X) {f : X → ℝ} (h1 : Integrable f μ.variation) (h2 : Integrable f ν.variation) :
    ∫ᵛ x, f x ∂•(μ - ν) = ∫ᵛ x, f x ∂•μ - ∫ᵛ x, f x ∂•ν := VectorMeasure.integral_sub_vectorMeasure h1 h2

theorem vintegral_smul_measure (c : ℝ) (μ : SignedMeasure X) (f : X → ℝ) : ∫ᵛ x, f x ∂•(c • μ) = c * ∫ᵛ x, f x ∂•μ := VectorMeasure.integral_smul_vectorMeasure f c

/-- Fubini's theorem for a signed measure and a parameter. -/
theorem vintegral_integral_swap (μ : SignedMeasure X) {Y : Type*} [MeasurableSpace Y] (κ : Measure Y) [SFinite κ] {f : X → Y → ℝ}
    (hf : Integrable (fun p : X × Y => f p.1 p.2) (μ.variation.prod κ)) : ∫ᵛ x, (∫ y, f x y ∂κ) ∂•μ = ∫ y, (∫ᵛ x, f x y ∂•μ) ∂κ := by
  have := finite_variation μ
  have hp : Integrable (fun p : X × Y => f p.1 p.2) (μ.toJordanDecomposition.posPart.prod κ) := hf.mono_measure (Measure.prod_mono (KernelNorm.posPart_le_variation μ) le_rfl)
  have hn : Integrable (fun p : X × Y => f p.1 p.2) (μ.toJordanDecomposition.negPart.prod κ) := hf.mono_measure (Measure.prod_mono (KernelNorm.negPart_le_variation μ) le_rfl)
  rw [KernelNorm.integral_jordan μ hf.integral_prod_left, integral_integral_swap hp, integral_integral_swap hn, ← integral_sub hp.integral_prod_right hn.integral_prod_right]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_left_ae] with y hy
  exact (KernelNorm.integral_jordan μ hy).symm

end General

/-! ### Convolutions -/

theorem tv_conv_le (μ ν : SignedMeasure Space) : tv (signedConv μ ν) ≤ tv μ * tv ν := by
  have := finite_variation μ
  have := finite_variation ν
  refine (tv_map_le (by fun_prop) _).trans (tv_le_of_le (mul_nonneg (tv_nonneg _) (tv_nonneg _)) ((VectorMeasure.variation_prod_le _).trans ?_))
  rw [Measure.smul_apply, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.ofReal_mul (tv_nonneg _), ofReal_tv, ofReal_tv, smul_eq_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)

/-- The integral against a convolution. -/
theorem vintegral_conv (μ ν : SignedMeasure Space) {f : Space → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    ∫ᵛ x, f x ∂•signedConv μ ν = ∫ᵛ x, (∫ᵛ y, f (x + y) ∂•ν) ∂•μ := by
  have := finite_variation μ
  have := finite_variation ν
  have hi : Integrable (fun p : Space × Space => f (p.1 + p.2)) (μ.variation.prod ν.variation) :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) M (.of_forall fun p => hM _)
  rw [signedConv, VectorMeasure.integral_map (by fun_prop) hf.aestronglyMeasurable (hi.prod_vectorMeasure), VectorMeasure.integral_prod_smul hi]
  congr 1
  ext
  simp

/-- The integrals of `sin(q·x)` vanish. Even measures have this property. -/
@[expose] def SineFree (μ : SignedMeasure Space) : Prop := ∀ q : Space, ∫ᵛ x, Real.sin ⟪q, x⟫ ∂•μ = 0

theorem vint_cos (μ : SignedMeasure Space) (q : Space) : Integrable (fun x => Real.cos ⟪q, x⟫) μ.variation :=
  vintegrable μ (Continuous.aestronglyMeasurable (by fun_prop)) fun _ => Real.abs_cos_le_one _

theorem vint_sin (μ : SignedMeasure Space) (q : Space) : Integrable (fun x => Real.sin ⟪q, x⟫) μ.variation :=
  vintegrable μ (Continuous.aestronglyMeasurable (by fun_prop)) fun _ => Real.abs_sin_le_one _

theorem abs_signedFourier_le (μ : SignedMeasure Space) (q : Space) : |signedFourier μ q| ≤ tv μ :=
  (abs_vintegral_le μ zero_le_one fun _ => Real.abs_cos_le_one _).trans_eq (one_mul _)

variable {μ ν : SignedMeasure Space}

theorem fourier_add (q : Space) : signedFourier (μ + ν) q = signedFourier μ q + signedFourier ν q := vintegral_add_measure μ ν (vint_cos μ q) (vint_cos ν q)

theorem fourier_sub (q : Space) : signedFourier (μ - ν) q = signedFourier μ q - signedFourier ν q := vintegral_sub_measure μ ν (vint_cos μ q) (vint_cos ν q)

theorem fourier_smul (c : ℝ) (q : Space) : signedFourier (c • μ) q = c * signedFourier μ q := vintegral_smul_measure c μ _

theorem SineFree.add (h1 : SineFree μ) (h2 : SineFree ν) : SineFree (μ + ν) := fun q => by
  rw [vintegral_add_measure μ ν (vint_sin μ q) (vint_sin ν q), h1, h2, add_zero]

theorem SineFree.sub (h1 : SineFree μ) (h2 : SineFree ν) : SineFree (μ - ν) := fun q => by
  rw [vintegral_sub_measure μ ν (vint_sin μ q) (vint_sin ν q), h1, h2, sub_zero]

theorem SineFree.smul (h1 : SineFree μ) (c : ℝ) : SineFree (c • μ) := fun q => by rw [vintegral_smul_measure, h1, mul_zero]

theorem integral_cos_add (h : SineFree μ) (q : Space) (a : ℝ) : ∫ᵛ x, Real.cos (a + ⟪q, x⟫) ∂•μ = Real.cos a * signedFourier μ q := by
  simp only [Real.cos_add]
  rw [VectorMeasure.integral_fun_sub ((vint_cos μ q).const_mul _) ((vint_sin μ q).const_mul _)]
  have e1 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (Real.cos a) fun x => Real.cos ⟪q, x⟫
  have e2 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (Real.sin a) fun x => Real.sin ⟪q, x⟫
  simp only [smul_eq_mul] at e1 e2
  rw [e1, e2, h q, mul_zero, sub_zero, signedFourier]

theorem integral_sin_add (h : SineFree μ) (q : Space) (a : ℝ) : ∫ᵛ x, Real.sin (a + ⟪q, x⟫) ∂•μ = Real.sin a * signedFourier μ q := by
  have h1 := integral_cos_add h q (a - Real.pi / 2)
  simpa only [sub_add_eq_add_sub, Real.cos_sub_pi_div_two] using h1

theorem fourier_conv (μ : SignedMeasure Space) (h2 : SineFree ν) (q : Space) : signedFourier (signedConv μ ν) q = signedFourier μ q * signedFourier ν q := by
  rw [signedFourier, vintegral_conv μ ν (by fun_prop) fun _ => Real.abs_cos_le_one _]
  simp only [inner_add_right, integral_cos_add h2]
  have e1 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (signedFourier ν q) fun x => Real.cos ⟪q, x⟫
  simp only [smul_eq_mul, mul_comm (signedFourier ν q)] at e1
  exact e1

theorem SineFree.conv (h1 : SineFree μ) (h2 : SineFree ν) : SineFree (signedConv μ ν) := fun q => by
  rw [vintegral_conv μ ν (by fun_prop) fun _ => Real.abs_sin_le_one _]
  simp only [inner_add_right, integral_sin_add h2]
  have e1 := VectorMeasure.integral_fun_smul (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (signedFourier ν q) fun x => Real.sin ⟪q, x⟫
  simp only [smul_eq_mul, mul_comm (signedFourier ν q)] at e1
  rw [e1, h1, zero_mul]

theorem fourier_zero (μ : SignedMeasure Space) : signedFourier μ 0 = μ Set.univ := by
  have := finite_variation μ
  simp [signedFourier, VectorMeasure.integral_const]

/-! ### Differences of positive measures and the point mass -/

theorem fourier_signedDiff (α β : Measure Space) [IsFiniteMeasure α] [IsFiniteMeasure β] (q : Space) :
    signedFourier (signedDiff α β) q = measureFourier α q - measureFourier β q := by
  have h (ν : Measure Space) [IsFiniteMeasure ν] : Integrable (fun x : Space => Real.cos ⟪q, x⟫) ν :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_cos_le_one _)
  exact KernelNorm.integral_signedDiff α β (h α) (h β)

theorem integral_sin_of_even {α : Measure Space} (h : IsEvenMeasure α) (q : Space) : ∫ x, Real.sin ⟪q, x⟫ ∂α = 0 := by
  have h1 : ∫ x, Real.sin ⟪q, x⟫ ∂α.map (fun x => -x) = ∫ x, Real.sin ⟪q, -x⟫ ∂α := integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))
  rw [show α.map (fun x => -x) = α from h] at h1
  simp only [inner_neg_right, Real.sin_neg, integral_neg] at h1
  linarith

theorem sineFree_signedDiff {α β : Measure Space} [IsFiniteMeasure α] [IsFiniteMeasure β] (h1 : ∀ q : Space, ∫ x, Real.sin ⟪q, x⟫ ∂α = 0)
    (h2 : ∀ q : Space, ∫ x, Real.sin ⟪q, x⟫ ∂β = 0) : SineFree (signedDiff α β) := fun q => by
  have h (ν : Measure Space) [IsFiniteMeasure ν] : Integrable (fun x : Space => Real.sin ⟪q, x⟫) ν :=
    .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (.of_forall fun x => Real.abs_sin_le_one _)
  rw [KernelNorm.integral_signedDiff α β (h α) (h β), h1, h2, sub_zero]

theorem fourier_dirac (q : Space) : signedFourier (VectorMeasure.dirac 0 1) q = 1 := by
  simp [signedFourier, VectorMeasure.integral_dirac]

theorem sineFree_dirac : SineFree (VectorMeasure.dirac 0 1) := fun q => by simp [VectorMeasure.integral_dirac]

end Phi44Eps.Proofs.CovFlow
