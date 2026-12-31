module

public import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Phi44Eps.Proofs.Foundations.LogLaplace.Moment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Unnormalised means of a finite ferromagnet as functions of the field and the matrix

Paper `paper/phi44eps.tex`, lines 199–210 and 5877. For a measurable `F` with `|F| ≤ C exp(C ∑(1 + φ²))` let
`ferroIntegral g b F J h = ∫ F(φ) exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩) dρ(φ)`, with `ρ` the product of the single-spin measures. The exponent is linear in the pair `(h, J)`, with the
random variables `φ(x)` and `φ(x)φ(y)/2`. So this is a weighted moment as in `LogLaplace/Moment.lean`; the growth of `F` is moved into the reference measure.

* `contDiff_ferroIntegral`: it is smooth in `h`;
* `hasFDerivAt_ferroIntegral`: a derivative in `h(x)` multiplies `F` by `φ(x)`;
* `hasDerivAt_ferroIntegral_matrix`: a derivative in `J` multiplies `F` by `½ ∑ J'(x,y) φ(x)φ(y)`.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44Eps.Proofs.Partition

variable {X : Type*} [Fintype X]

/-- `F` is measurable and at most `C exp(C ∑(1 + φ²))`. -/
@[expose] def QuadBounded (F : (X → ℝ) → ℝ) : Prop := Measurable F ∧ ∃ C : ℝ, ∀ φ, |F φ| ≤ C * Real.exp (C * quadWeight φ)

/-- `∫ F(φ) exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` under the product of the single-spin measures. -/
@[expose] def ferroIntegral (g : ℝ≥0∞) (b : ℝ) (F : (X → ℝ) → ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ℝ :=
  ∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X

private theorem const_nonneg {F : (X → ℝ) → ℝ} {C : ℝ} (hC : ∀ φ, |F φ| ≤ C * Real.exp (C * quadWeight φ)) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (Real.exp_pos _)

theorem quadBounded_one : QuadBounded fun _ : X → ℝ => (1 : ℝ) := by
  refine ⟨measurable_const, 1, fun φ => ?_⟩
  rw [abs_one, one_mul, one_mul]
  exact Real.one_le_exp (quadWeight_nonneg φ)

theorem quadBounded_mul_apply {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (x : X) : QuadBounded fun φ => F φ * φ x := by
  obtain ⟨hm, C, hC⟩ := hF
  have h0 := const_nonneg hC
  refine ⟨hm.mul (measurable_pi_apply x), C + 1, fun φ => ?_⟩
  have h1 : |φ x| ≤ Real.exp (quadWeight φ) := by linarith [abs_apply_le_quadWeight φ x, Real.add_one_le_exp (quadWeight φ)]
  rw [abs_mul]
  calc |F φ| * |φ x| ≤ C * Real.exp (C * quadWeight φ) * Real.exp (quadWeight φ) :=
        mul_le_mul (hC φ) h1 (abs_nonneg _) (by positivity)
    _ = C * Real.exp ((C + 1) * quadWeight φ) := by rw [mul_assoc, ← Real.exp_add, add_mul, one_mul]
    _ ≤ (C + 1) * Real.exp ((C + 1) * quadWeight φ) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Functions that grow at most exponentially in the norm. -/
theorem quadBounded_of_norm {F : (X → ℝ) → ℝ} (hm : Measurable F) (hF : ∃ C : ℝ, ∀ φ, |F φ| ≤ C * Real.exp (C * ‖φ‖)) : QuadBounded F := by
  obtain ⟨C, hC⟩ := hF
  have h0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC 0)) (Real.exp_pos _)
  refine ⟨hm, C, fun φ => (hC φ).trans ?_⟩
  have h1 : ‖φ‖ ≤ quadWeight φ := (pi_norm_le_iff_of_nonneg (quadWeight_nonneg φ)).mpr fun x => abs_apply_le_quadWeight φ x
  gcongr

theorem integrable_ferroIntegral {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ) (h : X → ℝ) :
    Integrable (fun φ => F φ * Real.exp (ferroExponent J h φ)) (ferroRef g b X) := by
  obtain ⟨hm, C, hC⟩ := hF
  have h0 := const_nonneg hC
  refine ((integrable_exp_quadWeight hg b (C + ((∑ x, ∑ y, |J x y|) + ∑ x, |h x|))).const_mul C).mono'
    (hm.mul (continuous_ferroExponent J h).rexp.measurable).aestronglyMeasurable (ae_of_all _ fun φ => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (hC φ) (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_ferroExponent_le J h φ))) (Real.exp_pos _).le (by positivity)

/-- Measurable functions of this growth are integrable under the law. -/
theorem integrable_ferroLaw_of_quadBounded {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ)
    (h : X → ℝ) : Integrable F (ferroLaw g b J h) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ferroPartition_pos hg b J h).ne')
  rw [ferroMeasure_eq, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrable_ferroIntegral hg b hF J h).congr (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-! ### The exponential family -/

/-- The random variables of the exponent: `φ(x)` and `φ(x)φ(y)/2`. -/
private def spinVar : X ⊕ X × X → (X → ℝ) → ℝ := Sum.elim (fun x φ => φ x) fun p φ => φ p.1 * φ p.2 / 2

/-- The parameters of the exponent. -/
private def param (J : Matrix X X ℝ) (h : X → ℝ) : X ⊕ X × X → ℝ := Sum.elim h fun p => J p.1 p.2

private theorem sum_param (J : Matrix X X ℝ) (h φ : X → ℝ) : ∑ j, param J h j * spinVar j φ = ferroExponent J h φ := by
  simp only [Fintype.sum_sum_type, param, spinVar, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, ferroExponent, Finset.sum_div]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [Fintype X] in
private theorem measurable_spinVar (j : X ⊕ X × X) : Measurable (spinVar j) := by
  rcases j with x | p <;> simp only [spinVar, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem abs_spinVar_le (j : X ⊕ X × X) (φ : X → ℝ) : |spinVar j φ| ≤ quadWeight φ := by
  rcases j with x | p
  · exact abs_apply_le_quadWeight φ x
  · have h (x : X) : 1 + φ x ^ 2 ≤ quadWeight φ :=
      Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
    have h1 := h p.1
    have h2 := h p.2
    simp only [spinVar, Sum.elim_inr]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (φ p.1 - φ p.2), sq_nonneg (φ p.1 + φ p.2)]

/-- The reference measure with the weight `exp(K ∑(1 + φ²))`. -/
private def weighted (g : ℝ≥0∞) (b K : ℝ) (X : Type*) [Fintype X] : Measure (X → ℝ) :=
  (ferroRef g b X).withDensity fun φ => ENNReal.ofReal (Real.exp (K * quadWeight φ))

private theorem integrable_exp_spinVar {g : ℝ≥0∞} (hg : 0 < g) (b K a : ℝ) :
    Integrable (fun φ : X → ℝ => Real.exp (a * LogLaplace.totalAbs spinVar φ)) (weighted g b K X) := by
  have hm : Measurable (LogLaplace.totalAbs (spinVar (X := X))) :=
    Finset.measurable_fun_sum _ fun j _ => continuous_abs.measurable.comp (measurable_spinVar j)
  have hle (φ : X → ℝ) : LogLaplace.totalAbs spinVar φ ≤ Fintype.card (X ⊕ X × X) * quadWeight φ := by
    refine (Finset.sum_le_sum fun j _ => abs_spinVar_le j φ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [weighted, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrable_exp_quadWeight hg b (K + |a| * Fintype.card (X ⊕ X × X))).mono' (by simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; fun_prop) (ae_of_all _ fun φ => ?_)
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, add_mul, mul_assoc]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right (le_abs_self a) (LogLaplace.totalAbs_nonneg _ φ)).trans
    (mul_le_mul_of_nonneg_left (hle φ) (abs_nonneg a))) _

/-- The integral with the additional factor `P` is a weighted moment. -/
private theorem ferroIntegral_eq_moment (g : ℝ≥0∞) (b K : ℝ) (F P : (X → ℝ) → ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroIntegral g b (fun φ => F φ * P φ) J h =
      LogLaplace.moment spinVar (weighted g b K X) (fun φ => F φ * Real.exp (-(K * quadWeight φ)) * P φ) (param J h) := by
  rw [LogLaplace.moment, weighted, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ferroIntegral]
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, sum_param, Real.exp_neg]
  field_simp

/-- The family is smooth in all its parameters, and a derivative multiplies `F` by one of the variables. -/
private theorem exists_family {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) :
    ∃ M : (X ⊕ X × X → ℝ) → ℝ, ContDiff ℝ ∞ M ∧ (∀ J h, ferroIntegral g b F J h = M (param J h)) ∧
      ∀ J h, HasFDerivAt M (∑ j, ferroIntegral g b (fun φ => F φ * spinVar j φ) J h •
        (ContinuousLinearMap.proj j : (X ⊕ X × X → ℝ) →L[ℝ] ℝ)) (param J h) := by
  obtain ⟨hm, C, hC⟩ := hF
  have h0 := const_nonneg hC
  -- the function without its growth, divided by a constant so that it is at most one
  set H : (X → ℝ) → ℝ := fun φ => (C + 1)⁻¹ * F φ * Real.exp (-(C * quadWeight φ)) with hH
  have hHm : AEMeasurable H (weighted g b C X) := by
    have : Measurable H := (hm.const_mul _).mul (by fun_prop)
    exact this.aemeasurable
  have hHb (φ : X → ℝ) : ‖H φ‖ ≤ LogLaplace.totalAbs spinVar φ ^ 0 := by
    rw [pow_zero, hH, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg (by positivity : 0 ≤ (C + 1)⁻¹), Real.exp_neg, mul_assoc,
      inv_mul_le_iff₀ (by linarith), ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_one]
    exact (hC φ).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have hY (j : X ⊕ X × X) : AEMeasurable (spinVar j) (weighted g b C X) := (measurable_spinVar j).aemeasurable
  have hexp := integrable_exp_spinVar (X := X) hg b C
  have hscale (P : (X → ℝ) → ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroIntegral g b (fun φ => F φ * P φ) J h =
      (C + 1) * LogLaplace.moment spinVar (weighted g b C X) (fun φ => H φ * P φ) (param J h) := by
    rw [ferroIntegral_eq_moment g b C, LogLaplace.moment, LogLaplace.moment, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    simp only [hH]
    field_simp
  refine ⟨fun θ => (C + 1) * LogLaplace.moment spinVar (weighted g b C X) H θ,
    contDiff_const.mul (LogLaplace.moment_contDiff hY hexp H hHm 0 hHb), fun J h => ?_, fun J h => ?_⟩
  · simpa only [mul_one] using hscale (fun _ => 1) J h
  · refine ((LogLaplace.moment_hasFDerivAt hY hexp hHm 0 hHb (param J h)).const_mul (C + 1)).congr_fderiv ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hscale, smul_smul]

/-! ### Derivatives in the field and in the matrix -/

theorem contDiff_ferroIntegral {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ) :
    ContDiff ℝ ∞ (ferroIntegral g b F J) := by
  obtain ⟨M, hM, he, -⟩ := exists_family hg b hF
  have hp : ContDiff ℝ ∞ (param J) := contDiff_pi.mpr fun j => by
    rcases j with x | p <;> simp only [param, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hc : ContDiff ℝ ∞ (M ∘ param J) := hM.comp hp
  rwa [show ferroIntegral g b F J = M ∘ param J from funext (he J)]

theorem hasFDerivAt_ferroIntegral {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) (J : Matrix X X ℝ) (h : X → ℝ) :
    HasFDerivAt (ferroIntegral g b F J)
      (∑ x, ferroIntegral g b (fun φ => F φ * φ x) J h • (ContinuousLinearMap.proj x : (X → ℝ) →L[ℝ] ℝ)) h := by
  obtain ⟨M, -, he, hd⟩ := exists_family hg b hF
  have hp : HasFDerivAt (param J) (ContinuousLinearMap.pi
      (Sum.elim (fun x => ContinuousLinearMap.proj x) fun _ => 0) : (X → ℝ) →L[ℝ] (X ⊕ X × X → ℝ)) h := by
    refine hasFDerivAt_pi.mpr fun j => ?_
    rcases j with x | p
    · exact hasFDerivAt_apply x h
    · exact hasFDerivAt_const _ _
  have hc := (hd J h).comp h hp
  rw [show ferroIntegral g b F J = M ∘ param J from funext (he J)]
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [spinVar, Fintype.sum_sum_type]

theorem hasDerivAt_ferroIntegral_matrix {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : QuadBounded F) {J : ℝ → Matrix X X ℝ}
    {J' : Matrix X X ℝ} {s : ℝ} (hJ : ∀ x y, HasDerivAt (fun r => J r x y) (J' x y) s) (h : X → ℝ) :
    HasDerivAt (fun r => ferroIntegral g b F (J r) h)
      (∑ x, ∑ y, J' x y / 2 * ferroIntegral g b (fun φ => F φ * φ x * φ y) (J s) h) s := by
  obtain ⟨M, -, he, hd⟩ := exists_family hg b hF
  have hp : HasDerivAt (fun r => param (J r) h) (param J' 0) s := by
    refine hasDerivAt_pi.mpr fun j => ?_
    rcases j with x | p
    · exact hasDerivAt_const _ _
    · exact hJ p.1 p.2
  have hc := (hd (J s) h).comp_hasDerivAt s hp
  rw [show (fun r => ferroIntegral g b F (J r) h) = M ∘ fun r => param (J r) h from funext fun r => he (J r) h]
  have h2 (x y : X) : ferroIntegral g b (fun φ => F φ * (φ x * φ y / 2)) (J s) h =
      ferroIntegral g b (fun φ => F φ * φ x * φ y) (J s) h / 2 := by
    rw [ferroIntegral, ferroIntegral, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun φ => by ring)
  have h3 : (∑ j, ferroIntegral g b (fun φ => F φ * spinVar j φ) (J s) h • (ContinuousLinearMap.proj j : (X ⊕ X × X → ℝ) →L[ℝ] ℝ)) (param J' 0) =
      ∑ j, ferroIntegral g b (fun φ => F φ * spinVar j φ) (J s) h * param J' 0 j := by
    simp [_root_.sum_apply]
  refine hc.congr_deriv (h3.trans ?_)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, param, spinVar, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_add, h2]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

end Phi44Eps.Proofs.Partition
