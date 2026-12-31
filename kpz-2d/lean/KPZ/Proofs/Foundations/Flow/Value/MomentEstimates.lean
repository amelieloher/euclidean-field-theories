module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Scalar estimates for the value moments

Use the even powers of the value in the drift formula at one centre.
A supremum bound on their expectations closes the two terms from
the bracket and the finite-variation part of the proof of Corollary 5.11.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace KPZ.Foundations.Value

theorem close_valueMoment {q : ℕ} (hq : 1 ≤ q) {a b U A : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hU : 0 ≤ U) (hA : 0 ≤ A)
    (h : A ^ (2 * q) ≤ a * U * A ^ (2 * q - 2) + b * U * A ^ (2 * q - 1)) :
    A ^ (2 * q) ≤ (2 * a) ^ q * U ^ q + (2 * b) ^ (2 * q) * U ^ (2 * q) := by
  by_cases hA1 : A ≤ Real.sqrt (2 * a * U)
  · calc
      _ ≤ Real.sqrt (2 * a * U) ^ (2 * q) := pow_le_pow_left₀ hA hA1 _
      _ = (2 * a) ^ q * U ^ q := by rw [pow_mul, Real.sq_sqrt (by positivity), mul_pow]
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  by_cases hA2 : A ≤ 2 * b * U
  · calc
      _ ≤ (2 * b * U) ^ (2 * q) := pow_le_pow_left₀ hA hA2 _
      _ = (2 * b) ^ (2 * q) * U ^ (2 * q) := mul_pow _ _ _
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  exfalso
  have hAp : 0 < A := (Real.sqrt_nonneg _).trans_lt (lt_of_not_ge hA1)
  have hc : 2 * a * U < A ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * a * U)]
    exact pow_lt_pow_left₀ (lt_of_not_ge hA1) (Real.sqrt_nonneg _) (by decide)
  have hh₁ := mul_lt_mul_of_pos_right hc (pow_pos hAp (2 * q - 2))
  have hh₂ := mul_lt_mul_of_pos_right (lt_of_not_ge hA2) (pow_pos hAp (2 * q - 1))
  have hp₁ : A ^ 2 * A ^ (2 * q - 2) = A ^ (2 * q) := by
    rw [← pow_add, show 2 + (2 * q - 2) = 2 * q by omega]
  have hp₂ : A * A ^ (2 * q - 1) = A ^ (2 * q) := by
    rw [← pow_succ', show 2 * q - 1 + 1 = 2 * q by omega]
  rw [hp₁] at hh₁
  rw [hp₂] at hh₂
  linarith

theorem powTestGrowth (p : ℕ) :
    let G := fun z : Fin 1 → ℝ => z 0 ^ p
    ∃ C N : ℝ, ∀ j ≤ 3, ∀ y, ‖iteratedFDeriv ℝ j G y‖ ≤ C * Real.exp (N * ‖y‖) := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g : ℝ → ℝ := (· ^ p)
  refine ⟨(p.factorial : ℝ), 1, ?_⟩
  intro j hj y
  have hg : ContDiff ℝ 3 g := contDiff_id.pow _
  change ‖iteratedFDeriv ℝ j (g ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg y (by exact_mod_cast hj), one_mul]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow, smul_eq_mul]
  simp only [norm_mul, Real.norm_eq_abs, Nat.abs_cast, abs_pow, Finset.abs_prod]
  have hp : |L y| ^ (p - j) ≤ ((p - j).factorial : ℝ) * Real.exp ‖y‖ := by
    have h := Real.pow_div_factorial_le_exp |L y| (abs_nonneg (L y)) (p - j)
    have hfac : 0 < ((p - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    calc
      _ ≤ Real.exp |L y| * ((p - j).factorial : ℝ) := (div_le_iff₀ hfac).mp h
      _ ≤ _ := by
        rw [mul_comm]
        gcongr
        exact norm_le_pi_norm y 0
  have hu : ∏ i, |L (u i)| ≤ ∏ i, ‖u i‖ :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => norm_le_pi_norm (u i) 0
  calc
    _ ≤ (∏ i, ‖u i‖) * ((p.descFactorial j : ℝ) * (((p - j).factorial : ℝ) * Real.exp ‖y‖)) := by
      gcongr
    _ ≤ _ := by
      rw [← mul_assoc (p.descFactorial j : ℝ), ← Nat.cast_mul]
      have hfac : p.descFactorial j * (p - j).factorial ≤ p.factorial := by
        by_cases h : j ≤ p
        · simpa only [Nat.mul_comm] using (Nat.factorial_mul_descFactorial h).le
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h), zero_mul]
          exact Nat.zero_le _
      rw [mul_comm (∏ i, ‖u i‖)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hfac) (Real.exp_pos _).le) (by positivity)

private theorem abs_pow_norm_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : AEStronglyMeasurable f μ) {n m : ℕ} (hm : 0 < m)
    {B : ℝ} (hB : 0 ≤ B) (h : eLpNorm f n μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun a => |f a| ^ m) ((n : ℝ≥0∞) / m) μ ≤ ENNReal.ofReal (B ^ m) := by
  have hdiv : ((n : ℝ≥0∞) / m) * m = n :=
    ENNReal.div_mul_cancel (by exact_mod_cast hm.ne') (by finiteness)
  have he := eLpNorm_norm_rpow f hf (p := (n : ℝ≥0∞) / m) (q := (m : ℝ))
    (by exact_mod_cast hm)
  simp only [Real.norm_eq_abs, Real.rpow_natCast, ENNReal.ofReal_natCast, hdiv,
    ENNReal.rpow_natCast] at he
  rw [he, ENNReal.ofReal_pow hB]
  gcongr

theorem valueMoment_holder {A : Type*} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    {f e : A → ℝ} (hf : AEStronglyMeasurable f μ) (he : AEStronglyMeasurable e μ)
    (he0 : ∀ a, 0 ≤ e a) {p r : ℕ} (hr : r < p)
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hF : eLpNorm f p μ ≤ ENNReal.ofReal B)
    (hE : eLpNorm e p μ ≤ ENNReal.ofReal K) :
    Integrable (fun a => |f a| ^ r * e a) μ ∧ ∫ a, |f a| ^ r * e a ∂μ ≤ B ^ r * K := by
  have h1p : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hprod : eLpNorm (fun a => |f a| ^ r * e a) 1 μ ≤ ENNReal.ofReal (B ^ r * K) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simpa only [pow_zero, one_mul] using
        (eLpNorm_le_eLpNorm_of_exponent_le (f := e) h1p).trans hE
    let u : ℝ := (p : ℝ) / r
    let v : ℝ := (p : ℝ) / (p - r : ℕ)
    have hpr : 0 < (p - r : ℕ) := by omega
    have hu : 1 < u := by
      exact (lt_div_iff₀ (by exact_mod_cast hr0)).2 (by simpa using (Nat.cast_lt.mpr hr : (r : ℝ) < p))
    have hc : u.HolderConjugate v := by
      apply Real.holderConjugate_iff.mpr
      refine ⟨hu, ?_⟩
      dsimp [u, v]
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      have hr' : (r : ℝ) ≠ 0 := by positivity
      have hp' : ((p - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpr.ne'
      field_simp
      rw [Nat.cast_sub hr.le]
      ring
    let := hc.ennrealOfReal
    have hU : ENNReal.ofReal u = (p : ℝ≥0∞) / r := by
      have hrR : (0 : ℝ) < r := by exact_mod_cast hr0
      change ENNReal.ofReal ((p : ℝ) / (r : ℝ)) = _
      rw [ENNReal.ofReal_div_of_pos hrR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have hV : ENNReal.ofReal v ≤ (p : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_self (by positivity)
      exact_mod_cast (show 1 ≤ p - r by omega)
    have hF' := abs_pow_norm_bound hf hr0 hB hF
    have hE' := (eLpNorm_le_eLpNorm_of_exponent_le (f := e) hV).trans hE
    rw [← hU] at hF'
    have hmul := eLpNorm_smul_le_mul_eLpNorm (r := 1) (p := ENNReal.ofReal u)
      (q := ENNReal.ofReal v) (hf.norm.pow r) he
    rw [ENNReal.ofReal_mul (pow_nonneg hB _)]
    apply le_trans _ (mul_le_mul' hF' hE')
    simpa only [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Pi.pow_def, Pi.mul_def] using hmul
  have hme : AEStronglyMeasurable (fun a => |f a| ^ r * e a) μ := by
    simpa only [Real.norm_eq_abs, Pi.pow_def, Pi.mul_def] using (hf.norm.pow r).mul he
  have hi : Integrable (fun a => |f a| ^ r * e a) μ := memLp_one_iff_integrable.mp
    (memLp_iff.mpr (hprod.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hme] at hprod
  have hpos (a) : 0 ≤ |f a| ^ r * e a := mul_nonneg (pow_nonneg (abs_nonneg _) _) (he0 a)
  have hEq : ∀ a, ‖|f a| ^ r * e a‖ₑ = ENNReal.ofReal (|f a| ^ r * e a) := by
    intro a
    rw [← ofReal_norm, Real.norm_of_nonneg (hpos a)]
  simp_rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)] at hprod
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hB _) hK)).mp hprod

theorem powerDrift (p : ℕ) (u e : ℝ) :
    let G := fun z : Fin 1 → ℝ => z 0 ^ p
    ((∑ a : Fin 1, ∑ b : Fin 1, iteratedFDeriv ℝ 2 G (fun _ => u)
        ![Pi.single a 1, Pi.single b 1] * e) -
      ∑ a : Fin 1, fderiv ℝ G (fun _ => u) (Pi.single a 1) * e) / 2 =
      ((p.descFactorial 2 : ℝ) / 2) * u ^ (p - 2) * e -
        ((p : ℝ) / 2) * u ^ (p - 1) * e := by
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g : ℝ → ℝ := (· ^ p)
  have hg : ContDiff ℝ 3 g := contDiff_id.pow _
  have hD1 := L.iteratedFDeriv_comp_right hg (fun _ => u) (i := 1) (by norm_num)
  have hD2 := L.iteratedFDeriv_comp_right hg (fun _ => u) (i := 2) (by norm_num)
  have hd1 : fderiv ℝ (g ∘ L) (fun _ => u) (Pi.single 0 1) = p * u ^ (p - 1) := by
    rw [← iteratedFDeriv_one_apply (fun _ => Pi.single 0 1)]
    rw [hD1, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
    simp [L]
  have hd2 : iteratedFDeriv ℝ 2 (g ∘ L) (fun _ => u) ![Pi.single 0 1, Pi.single 0 1] =
      p.descFactorial 2 * u ^ (p - 2) := by
    rw [hD2, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_pow]
    simp [L, Fin.prod_univ_two]
  dsimp only
  simp only [Fin.sum_univ_one]
  change ((iteratedFDeriv ℝ 2 (g ∘ L) _ ![Pi.single 0 1, Pi.single 0 1] * e) -
    fderiv ℝ (g ∘ L) _ (Pi.single 0 1) * e) / 2 = _
  rw [hd1, hd2]
  ring

theorem integral_triple_swap {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} {ν : Measure B} {ρ : Measure C} [SFinite μ] [SFinite ν] [SFinite ρ]
    {f : A → B → C → ℝ} (hf : Integrable (fun p : A × (B × C) => f p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod ρ))) :
    ∫ a, ∫ b, ∫ c, f a b c ∂ρ ∂ν ∂μ = ∫ b, ∫ a, ∫ c, f a b c ∂ρ ∂μ ∂ν := by
  have ha := (measurePreserving_prodAssoc μ ν ρ).integrable_comp_of_integrable hf
  let F (p : (A × B) × C) := f p.1.1 p.1.2 p.2
  have hF : Integrable F ((μ.prod ν).prod ρ) := ha
  have hi := hF.integral_prod_left
  exact integral_integral_swap (f := fun a b => ∫ c, f a b c ∂ρ) hi

end KPZ.Foundations.Value
