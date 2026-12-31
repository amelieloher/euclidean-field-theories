module

public import Phi44Eps.Statements.Foundations.FndA.FerroLaw
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Finite ferromagnets are probability measures

Paper `paper/phi44eps.tex`, lines 744–749. The target is `ferroLawIsProbability`. The rest is meant to be imported by later files:

* `ferroRef g b X`: the product of the single-spin measures; `quadWeight φ = ∑ (1 + φ(x)²)`;
* `abs_ferroExponent_le`: the exponent is at most `(∑|J| + ∑|h|) · quadWeight`;
* `integrable_exp_quadWeight`: `exp(K · quadWeight)` is integrable under `ferroRef`, for every `K` and every `0 < g ≤ ∞`;
* `ferroPartition_pos`, `ferroPartition_lt_top`, `isProbabilityMeasure_ferroLaw`, `integrable_ferroLaw`;
* `integral_ferroLaw`: `∫ F dferroLaw = (∫ F w) / (∫ w)` with `w = exp(ferroExponent J h)`;
* closure of `ExpBounded` under products, and `expBounded_ferroExponent`.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

/-! ### One spin -/

private theorem quartic_bound {a : ℝ} (ha : 0 < a) (K x : ℝ) :
    K * (1 + x ^ 2) - a * x ^ 4 ≤ (K + (K + 1) ^ 2 / (4 * a)) - 1 * x ^ 2 := by
  have h : 0 ≤ (2 * a * x ^ 2 - (K + 1)) ^ 2 / (4 * a) := by positivity
  have e : (2 * a * x ^ 2 - (K + 1)) ^ 2 / (4 * a) = a * x ^ 4 - (K + 1) * x ^ 2 + (K + 1) ^ 2 / (4 * a) := by
    field_simp
    ring
  linarith

/-- One spin has all Gaussian moments, for `0 < g ≤ ∞`. -/
theorem integrable_exp_singleSpin {g : ℝ≥0∞} (hg : 0 < g) (b K : ℝ) :
    Integrable (fun x : ℝ => Real.exp (K * (1 + x ^ 2))) (singleSpin g b) := by
  have hc : Continuous fun x : ℝ => Real.exp (K * (1 + x ^ 2)) := by fun_prop
  by_cases ht : g = ⊤
  · subst ht
    rw [singleSpin_top]
    exact (integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))
  · have ha : 0 < g.toReal / 4 := by
      have := ENNReal.toReal_pos hg.ne' ht
      positivity
    rw [singleSpin, ite_eq_right ht, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    refine (((integrable_exp_neg_mul_sq one_pos).const_mul
      (Real.exp (K + (K + 1) ^ 2 / (4 * (g.toReal / 4)))))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add, ← Real.exp_add, Real.norm_eq_abs, Real.abs_exp,
      Real.exp_le_exp]
    linarith [quartic_bound ha K x]

theorem singleSpin_ne_zero (g : ℝ≥0∞) (b : ℝ) : singleSpin g b ≠ 0 := by
  by_cases ht : g = ⊤
  · subst ht
    rw [singleSpin_top]
    intro h
    have := congrArg (fun μ : Measure ℝ => μ Set.univ) h
    simp at this
  · rw [singleSpin, ite_eq_right ht]
    intro h
    rw [withDensity_eq_zero_iff (by fun_prop)] at h
    have h' : ∀ᵐ _ : ℝ, False := by
      filter_upwards [h] with x hx
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
      exact absurd (Real.exp_pos _) (not_lt.mpr hx)
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h'
    exact NeZero.ne (volume : Measure ℝ) h'

/-! ### The product measure -/

variable {X : Type*} [Fintype X]

/-- The product of the single-spin measures, the reference measure of `ferroMeasure`. -/
@[expose] def ferroRef (g : ℝ≥0∞) (b : ℝ) (X : Type*) [Fintype X] : Measure (X → ℝ) := Measure.pi fun _ => singleSpin g b

/-- The quadratic function `∑ₓ (1 + φ(x)²)`, which bounds every exponent of a ferromagnet. -/
@[expose] def quadWeight (φ : X → ℝ) : ℝ := ∑ x, (1 + φ x ^ 2)

theorem ferroMeasure_eq (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroMeasure g b J h = (ferroRef g b X).withDensity fun φ => ENNReal.ofReal (Real.exp (ferroExponent J h φ)) := rfl

@[fun_prop]
theorem continuous_quadWeight : Continuous (quadWeight : (X → ℝ) → ℝ) := by
  unfold quadWeight
  fun_prop

@[fun_prop]
theorem continuous_ferroExponent (J : Matrix X X ℝ) (h : X → ℝ) : Continuous (ferroExponent J h) := by
  unfold ferroExponent
  fun_prop

theorem quadWeight_nonneg (φ : X → ℝ) : 0 ≤ quadWeight φ := Finset.sum_nonneg fun x _ => by positivity

theorem abs_apply_le_quadWeight (φ : X → ℝ) (x : X) : |φ x| ≤ quadWeight φ := by
  have h1 : 1 + φ x ^ 2 ≤ quadWeight φ :=
    Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
  have h2 : |φ x| ≤ 1 + φ x ^ 2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|φ x| - 1), abs_nonneg (φ x)]
  exact h2.trans h1

theorem sum_abs_le_quadWeight (φ : X → ℝ) : ∑ x, |φ x| ≤ quadWeight φ := by
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← sq_abs]
  nlinarith [sq_nonneg (|φ x| - 1), abs_nonneg (φ x)]

private theorem abs_mul_le_quadWeight (φ : X → ℝ) (x y : X) : |φ x * φ y| ≤ quadWeight φ := by
  have hx : 1 + φ x ^ 2 ≤ quadWeight φ :=
    Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ x)
  have hy : 1 + φ y ^ 2 ≤ quadWeight φ :=
    Finset.single_le_sum (f := fun x => 1 + φ x ^ 2) (fun y _ => by positivity) (Finset.mem_univ y)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (φ x - φ y), sq_nonneg (φ x + φ y)]

/-- The exponent `½⟨φ,Jφ⟩ + ⟨h,φ⟩` is at most `(∑|J| + ∑|h|) ∑(1 + φ²)`. -/
theorem abs_ferroExponent_le (J : Matrix X X ℝ) (h φ : X → ℝ) :
    |ferroExponent J h φ| ≤ ((∑ x, ∑ y, |J x y|) + ∑ x, |h x|) * quadWeight φ := by
  have hQ := quadWeight_nonneg φ
  have h1 : |∑ x, ∑ y, J x y * φ x * φ y| ≤ (∑ x, ∑ y, |J x y|) * quadWeight φ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mul_le_quadWeight φ x y) (abs_nonneg _)
  have h2 : |∑ x, h x * φ x| ≤ (∑ x, |h x|) * quadWeight φ := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_quadWeight φ x) (abs_nonneg _)
  have h3 : 0 ≤ (∑ x, ∑ y, |J x y|) * quadWeight φ := (abs_nonneg _).trans h1
  unfold ferroExponent
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_two, add_mul]
  linarith

/-- `exp(K ∑(1 + φ²))` is integrable under the product of the single-spin measures. -/
theorem integrable_exp_quadWeight {g : ℝ≥0∞} (hg : 0 < g) (b K : ℝ) :
    Integrable (fun φ : X → ℝ => Real.exp (K * quadWeight φ)) (ferroRef g b X) := by
  have := Integrable.fintype_prod (ι := X) (μ := fun _ => singleSpin g b) (f := fun _ x => Real.exp (K * (1 + x ^ 2)))
    fun _ => integrable_exp_singleSpin hg b K
  refine this.congr (ae_of_all _ fun φ => ?_)
  simp only [quadWeight, Finset.mul_sum, Real.exp_sum]

/-- A continuous function bounded by `C exp(K ∑(1 + φ²))` is integrable under the product of the single-spin measures. -/
theorem integrable_ferroRef_of_le {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F) (C K : ℝ)
    (hle : ∀ φ, |F φ| ≤ C * Real.exp (K * quadWeight φ)) : Integrable F (ferroRef g b X) :=
  ((integrable_exp_quadWeight hg b K).const_mul C).mono' hF.aestronglyMeasurable (ae_of_all _ hle)

/-! ### Functions of exponential growth -/

/-- A function of exponential growth is at most `C exp(C ∑(1 + φ²))` with `C ≥ 0`. -/
theorem expBounded_le_quadWeight {F : (X → ℝ) → ℝ} (hF : ExpBounded F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ, |F φ| ≤ C * Real.exp (C * quadWeight φ) := by
  obtain ⟨C, hC⟩ := hF
  have h0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  refine ⟨C, h0, fun φ => (hC φ).trans ?_⟩
  have := sum_abs_le_quadWeight φ
  gcongr

theorem expBounded_mul {F G : (X → ℝ) → ℝ} (hF : ExpBounded F) (hG : ExpBounded G) : ExpBounded fun φ => F φ * G φ := by
  obtain ⟨C, hC⟩ := hF
  obtain ⟨D, hD⟩ := hG
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  refine ⟨C * D + (C + D), fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hCD : 0 ≤ C * D := mul_nonneg hC0 hD0
  calc |F φ * G φ| = |F φ| * |G φ| := abs_mul _ _
    _ ≤ (C * Real.exp (C * ∑ x, |φ x|)) * (D * Real.exp (D * ∑ x, |φ x|)) :=
        mul_le_mul (hC φ) (hD φ) (abs_nonneg _) (by positivity)
    _ = C * D * Real.exp ((C + D) * ∑ x, |φ x|) := by rw [add_mul, Real.exp_add]; ring
    _ ≤ (C * D + (C + D)) * Real.exp ((C * D + (C + D)) * ∑ x, |φ x|) := by
        have h1 : C * D ≤ C * D + (C + D) := by linarith
        have h2 : C + D ≤ C * D + (C + D) := by linarith
        exact mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hS)) (Real.exp_pos _).le (hCD.trans h1)

theorem expBounded_const (c : ℝ) : ExpBounded fun _ : X → ℝ => c := by
  refine ⟨|c|, fun φ => ?_⟩
  have hS : 0 ≤ ∑ x, |φ x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  exact le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp (by positivity))

/-- The exponent of a ferromagnet, a polynomial of degree two, is of exponential growth. -/
theorem expBounded_ferroExponent (J : Matrix X X ℝ) (h : X → ℝ) : ExpBounded (ferroExponent J h) := by
  set M := (∑ x, ∑ y, |J x y|) + ∑ x, |h x| with hM
  have hM0 : 0 ≤ M := by positivity
  have hN : (0 : ℝ) ≤ Fintype.card X := Nat.cast_nonneg _
  refine ⟨M * (Fintype.card X + 2) + 2, fun φ => (abs_ferroExponent_le J h φ).trans ?_⟩
  rw [← hM]
  set S := ∑ x, |φ x| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ => abs_nonneg _
  have h1 : quadWeight φ ≤ Fintype.card X + S ^ 2 := by
    have : ∑ x, φ x ^ 2 ≤ S ^ 2 := by
      simp_rw [← sq_abs (φ _)]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun x _ => abs_nonneg _
    simp only [quadWeight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have h2 : 1 ≤ Real.exp (2 * S) := Real.one_le_exp (by positivity)
  have h3 : S ^ 2 ≤ Real.exp (2 * S) := by
    have : S ≤ Real.exp S := by linarith [Real.add_one_le_exp S]
    calc S ^ 2 ≤ Real.exp S ^ 2 := by gcongr
      _ = Real.exp (2 * S) := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : quadWeight φ ≤ (Fintype.card X + 2) * Real.exp (2 * S) := by nlinarith
  calc M * quadWeight φ ≤ M * ((Fintype.card X + 2) * Real.exp (2 * S)) := by gcongr
    _ = (M * (Fintype.card X + 2)) * Real.exp (2 * S) := by ring
    _ ≤ (M * (Fintype.card X + 2) + 2) * Real.exp ((M * (Fintype.card X + 2) + 2) * S) := by
        have : 0 ≤ M * (Fintype.card X + 2) := by positivity
        gcongr <;> linarith

/-! ### The law -/

/-- `F exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)` is integrable under the product of the single-spin measures. -/
theorem integrable_mul_exp_ferroExponent {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ}
    (hF : Continuous F) (hb : ExpBounded F) : Integrable (fun φ => F φ * Real.exp (ferroExponent J h φ)) (ferroRef g b X) := by
  obtain ⟨C, hC0, hC⟩ := expBounded_le_quadWeight hb
  refine integrable_ferroRef_of_le hg b (by fun_prop) C (C + ((∑ x, ∑ y, |J x y|) + ∑ x, |h x|)) fun φ => ?_
  rw [abs_mul, Real.abs_exp, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul (hC φ) (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_ferroExponent_le J h φ))) (Real.exp_pos _).le (by positivity)

theorem integrable_exp_ferroExponent {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    Integrable (fun φ => Real.exp (ferroExponent J h φ)) (ferroRef g b X) := by
  simpa only [one_mul] using integrable_mul_exp_ferroExponent hg b J h (F := fun _ => 1) continuous_const (expBounded_const 1)

theorem ferroPartition_eq_ofReal {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroPartition g b J h = ENNReal.ofReal (∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X) := by
  rw [ferroPartition, ferroMeasure_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal (integrable_exp_ferroExponent hg b J h) (ae_of_all _ fun _ => (Real.exp_pos _).le)]

theorem integral_exp_ferroExponent_pos {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    0 < ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X := by
  have : NeZero (ferroRef g b X) := ⟨by
    rw [ferroRef, ← Measure.measure_univ_ne_zero, Measure.pi_univ, Finset.prod_ne_zero_iff]
    exact fun _ _ => Measure.measure_univ_ne_zero.mpr (singleSpin_ne_zero g b)⟩
  exact integral_exp_pos (integrable_exp_ferroExponent hg b J h)

theorem ferroPartition_pos {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : 0 < ferroPartition g b J h := by
  rw [ferroPartition_eq_ofReal hg]
  exact ENNReal.ofReal_pos.mpr (integral_exp_ferroExponent_pos hg b J h)

theorem ferroPartition_lt_top {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : ferroPartition g b J h < ⊤ := by
  rw [ferroPartition_eq_ofReal hg]
  exact ENNReal.ofReal_lt_top

theorem isProbabilityMeasure_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    IsProbabilityMeasure (ferroLaw g b J h) :=
  ferroLaw_isProbabilityMeasure (ferroPartition_pos hg b J h).ne' (ferroPartition_lt_top hg b J h).ne

/-- Continuous functions of exponential growth are integrable under the law of a finite ferromagnet. -/
theorem integrable_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) {F : (X → ℝ) → ℝ} (hF : Continuous F)
    (hb : ExpBounded F) : Integrable F (ferroLaw g b J h) := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ferroPartition_pos hg b J h).ne')
  rw [ferroMeasure_eq, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (integrable_mul_exp_ferroExponent hg b J h hF hb).congr (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- `∫ F dferroLaw = (∫ F w) / (∫ w)` with `w = exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)`, for every function `F`. -/
theorem integral_ferroLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ∫ φ, F φ ∂ferroLaw g b J h =
      (∫ φ, F φ * Real.exp (ferroExponent J h φ) ∂ferroRef g b X) / ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X := by
  rw [ferroLaw, integral_smul_measure, ferroPartition_eq_ofReal hg, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_exp_ferroExponent_pos hg b J h).le, ferroMeasure_eq,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun φ => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

/-- Finite ferromagnets have a finite positive partition function and all exponential moments (line 744). -/
theorem ferroLawIsProbability : Phi44Eps.FerroLawIsProbability.Stmt := fun _ _ _ b J h hg =>
  ⟨(ferroPartition_pos hg b J h).ne', (ferroPartition_lt_top hg b J h).ne, fun _ hF hb => integrable_ferroLaw hg b J h hF hb⟩

end Phi44Eps.Proofs
