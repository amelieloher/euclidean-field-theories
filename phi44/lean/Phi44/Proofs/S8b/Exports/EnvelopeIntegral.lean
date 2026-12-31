module

public import Phi44.Defs.S8a.Growth
public import Phi44.Defs.S8b.Waves
import Phi44.Proofs.S8b.Exports.ExponentialMoments
public import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrating the remainder envelope

The sub-Gaussian site bound in (S3) controls the expected Hessian error
in Proposition 8.22, paper line 2635.
-/

namespace Phi44.Proofs

open MeasureTheory
open scoped ENNReal

/-- Site moments bound the second moment of any fixed linear exponential. -/
public theorem exports_site_exp_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : 0 < C)
    (h : ∀ s : ℝ, 2 ≤ s →
      (∫⁻ x, ‖f x‖ₑ ^ s ∂μ) ^ (1 / s) ≤ ENNReal.ofReal (C * Real.sqrt s))
    (q : ℝ) :
    let a := (4 * C ^ 2 * Real.exp 1)⁻¹
    MemLp (fun x => Real.exp (q * |f x|)) 2 μ ∧
      (∫ x, Real.exp (q * |f x|) ∂μ) ≤ 2 * Real.exp (q ^ 2 / a) := by
  intro a
  have ha : 0 < a := by dsimp [a]; positivity
  let W (x : Ω) := Real.exp (a * f x ^ 2)
  have hw : Measurable W := by unfold W; fun_prop
  have hw₂ : (∫⁻ x, ENNReal.ofReal (W x) ∂μ) ≤ 2 :=
    exports_site_square_exp hf hC h
  have hwI : Integrable W μ := by
    refine ⟨hw.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖W x‖ₑ ∂μ) < ⊤
    unfold W
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hw₂.trans_lt (by simp)
  have hwR : (∫ x, W x ∂μ) ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Real.exp_nonneg _) hw.aestronglyMeasurable]
    calc
      _ ≤ (2 : ℝ≥0∞).toReal := ENNReal.toReal_mono (by norm_num) hw₂
      _ = 2 := by norm_num
  have hpoint (x : Ω) : 2 * (q * |f x|) ≤ q ^ 2 / a + a * f x ^ 2 := by
    have hh : 0 ≤ (q - a * |f x|) ^ 2 := sq_nonneg _
    rw [← sq_abs (f x)]
    apply (le_of_mul_le_mul_right ?_ ha)
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    linarith only [hh]
  let E (x : Ω) := Real.exp (q * |f x|)
  have he : Measurable E := by unfold E; fun_prop
  have hEtwo (x : Ω) : E x ^ 2 ≤ Real.exp (q ^ 2 / a) * W x := by
    dsimp only [E]
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← two_mul]
    exact Real.exp_le_exp.mpr (hpoint x)
  have hE : MemLp E 2 μ := by
    refine (memLp_two_iff_integrable_sq he.aestronglyMeasurable).mpr ?_
    exact (hwI.const_mul _).mono' (he.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hEtwo x)
  refine ⟨hE, ?_⟩
  have hpoint' (x : Ω) : q * |f x| ≤ q ^ 2 / a + a * f x ^ 2 := by
    have hc : 0 ≤ q ^ 2 / a + a * f x ^ 2 := by positivity
    linarith only [hc, hpoint x]
  calc
    (∫ x, E x ∂μ) ≤ ∫ x, Real.exp (q ^ 2 / a) * W x ∂μ := by
      refine integral_mono (hE.integrable (by norm_num)) (hwI.const_mul _) fun x => ?_
      dsimp only [E, W]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (hpoint' x)
    _ = Real.exp (q ^ 2 / a) * ∫ x, W x ∂μ := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hwR (Real.exp_nonneg _)

/-- A sitewise exponential-moment bound gives the mean of a two-site
envelope with a uniform summable coefficient. -/
public theorem exports_envGrowth_integral {N : ℕ} [NeZero N]
    {μ : Measure (TorusField N)} {r A : ℝ} (hr : 0 < r)
    (hsite : ∀ x : TorusSite N, MemLp (fun φ => Real.exp |φ x|) 2 μ)
    (hmean : ∀ x : TorusSite N, (∫ φ, Real.exp |φ x| ∂μ) ≤ A)
    [IsProbabilityMeasure μ] (hA : 0 ≤ A) {k : ℕ} (xs : Fin k → TorusSite N) :
    MemLp (envGrowth r 1 xs) 2 μ ∧
      (∫ φ, envGrowth r 1 xs φ ∂μ) ≤ A * coerciveExpMass r * env r 1 xs := by
  let W (z : TorusSite N) := Real.exp (-r * ∑ i, torusDist z (xs i))
  let D (z u : TorusSite N) := Real.exp (-r * torusDist z u)
  let F (z : TorusSite N) (φ : TorusField N) :=
    ∑ u, D z u * Real.exp |φ u|
  have hform : envGrowth r 1 xs = fun φ => ∑ z, W z * F z φ := by
    funext φ
    simp only [envGrowth, W, D, F, Real.exp_add, Pi.one_apply, one_mul]
  have hF (z : TorusSite N) : MemLp (F z) 2 μ :=
    memLp_finsetSum _ fun u _ => (hsite u).const_mul _
  refine ⟨hform ▸ ?_, ?_⟩
  · exact memLp_finsetSum _ fun z _ => (hF z).const_mul _
  · rw [hform, integral_finsetSum _ (fun z _ => ((hF z).integrable (by norm_num)).const_mul _)]
    simp_rw [integral_const_mul]
    have hrow (z : TorusSite N) : (∫ φ, F z φ ∂μ) ≤ A * coerciveExpMass r := by
      dsimp only [F]
      rw [integral_finsetSum _ (fun u _ => ((hsite u).integrable (by norm_num)).const_mul _)]
      simp_rw [integral_const_mul]
      calc
        _ ≤ ∑ u, D z u * A := Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hmean u) (Real.exp_nonneg _)
        _ = A * ∑ u, D z u := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (coercive_sum_exp r hr z) hA
    calc
      _ ≤ ∑ z, W z * (A * coerciveExpMass r) := Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hrow z) (Real.exp_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul, mul_comm]
        simp only [env, W, Pi.one_apply, one_mul]

end Phi44.Proofs
