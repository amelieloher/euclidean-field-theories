module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Phi44Eps.Proofs.Foundations.ItoMean.Moments
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.Linarith

/-!
# The increments of an additive noise

A step of `ItoMean.Stmt`: an increment `M_t - M_s` of an additive noise (`IsAdditiveNoise`) has mean zero, the covariance `½∫_s^t (S + Sᵀ)`, and moments of the order of the
powers of `√(t-s)`. All this is read off the characteristic function.
-/

open MeasureTheory ProbabilityTheory Set

namespace Phi44Eps.Proofs.MeanIto

section Vector

variable {X Ω : Type*} [Fintype X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → X → ℝ} {A : Matrix X X ℝ}

/-- The linear functions of a vector with a Gaussian characteristic function are Gaussian. -/
private theorem law_linear (mg : Measurable g)
    (h : ∀ ξ : X → ℝ, ∫ ω, Complex.exp (((∑ x, ξ x * g ω x : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp (((-(1 / 2) * ∑ x, ∑ y, ξ x * A x y * ξ y : ℝ)) : ℂ))
    (ξ : X → ℝ) : 0 ≤ ∑ x, ∑ y, ξ x * A x y * ξ y ∧
      P.map (fun ω => ∑ x, ξ x * g ω x) = gaussianReal 0 (∑ x, ∑ y, ξ x * A x y * ξ y).toNNReal := by
  have hv : 0 ≤ ∑ x, ∑ y, ξ x * A x y * ξ y := by
    have h1 : ‖∫ ω, Complex.exp (((∑ x, ξ x * g ω x : ℝ) : ℂ) * Complex.I) ∂P‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := P) (C := 1) (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I (∑ x, ξ x * g ω x)).le)
    rw [h ξ, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff] at h1
    linarith
  refine ⟨hv, ?_⟩
  have mξ : Measurable fun ω => ∑ x, ξ x * g ω x := Finset.measurable_fun_sum _ fun x _ => ((measurable_pi_apply x).comp mg).const_mul _
  have : IsProbabilityMeasure (P.map fun ω => ∑ x, ξ x * g ω x) := (Measure.isProbabilityMeasure_map_iff mξ.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, integral_map mξ.aemeasurable (by fun_prop)]
  have h2 := h (θ • ξ)
  have e1 (ω : Ω) : (∑ x, (θ • ξ) x * g ω x : ℝ) = θ * ∑ x, ξ x * g ω x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : (∑ x, ∑ y, (θ • ξ) x * A x y * (θ • ξ) y : ℝ) = θ ^ 2 * ∑ x, ∑ y, ξ x * A x y * ξ y := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [e1, e2] at h2
  simp only [Complex.ofReal_mul] at h2 ⊢
  rw [h2]
  congr 1
  rw [Real.coe_toNNReal _ hv]
  push_cast
  ring

private theorem absMoment (v : ℝ) (hv : 0 ≤ v) (p : ℕ) :
    Integrable (fun x : ℝ => ‖x‖ ^ p) (gaussianReal 0 v.toNNReal) ∧
      ∫ x, ‖x‖ ^ p ∂gaussianReal 0 v.toNNReal = √v ^ p * ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 := by
  refine ⟨(memLp_id_gaussianReal (p : NNReal)).integrable_norm_pow', ?_⟩
  have h : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (√v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt hv, hv]
  rw [h, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [norm_mul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg v)])

/-- Mean, second moment and absolute moments of the linear functions. -/
private theorem linear_moments (mg : Measurable g)
    (h : ∀ ξ : X → ℝ, ∫ ω, Complex.exp (((∑ x, ξ x * g ω x : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp (((-(1 / 2) * ∑ x, ∑ y, ξ x * A x y * ξ y : ℝ)) : ℂ))
    (ξ : X → ℝ) : ∫ ω, ∑ x, ξ x * g ω x ∂P = 0 ∧ ∫ ω, (∑ x, ξ x * g ω x) ^ 2 ∂P = ∑ x, ∑ y, ξ x * A x y * ξ y ∧
      MemLp (fun ω => ∑ x, ξ x * g ω x) 2 P ∧
      ∀ p : ℕ, Integrable (fun ω => ‖∑ x, ξ x * g ω x‖ ^ p) P ∧
        ∫ ω, ‖∑ x, ξ x * g ω x‖ ^ p ∂P = √(∑ x, ∑ y, ξ x * A x y * ξ y) ^ p * ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1 := by
  obtain ⟨hv, hl⟩ := law_linear mg h ξ
  have mξ : Measurable fun ω => ∑ x, ξ x * g ω x := Finset.measurable_fun_sum _ fun x _ => ((measurable_pi_apply x).comp mg).const_mul _
  refine ⟨?_, ?_, ?_, fun p => ?_⟩
  · have := integral_map (μ := P) mξ.aemeasurable (f := fun x : ℝ => x) (by fun_prop)
    rw [← this, hl]
    exact integral_id_gaussianReal
  · have := integral_map (μ := P) mξ.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
    rw [← this, hl]
    have h2 := variance_id_gaussianReal (μ := 0) (v := (∑ x, ∑ y, ξ x * A x y * ξ y).toNNReal)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
    simpa [hv] using h2
  · have := memLp_id_gaussianReal (μ := 0) (v := (∑ x, ∑ y, ξ x * A x y * ξ y).toNNReal) 2
    rw [← hl] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id mξ.aemeasurable).1 this
  · obtain ⟨h1, h2⟩ := absMoment _ hv p
    rw [← hl] at h1 h2
    refine ⟨(integrable_map_measure (by fun_prop) mξ.aemeasurable).1 h1, ?_⟩
    rw [← h2, integral_map mξ.aemeasurable (by fun_prop)]

end Vector

variable {X Ω : Type*} [Fintype X] {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ m} {T : ℝ} {S : ℝ → Matrix X X ℝ} {M : ℝ → Ω → X → ℝ}

omit [Fintype X] in
private theorem intervalIntegrable_entry (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x y : X) :
    IntervalIntegrable (fun u => S u x y) volume s t :=
  ((hS x y).mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst

private theorem noise_charFun (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hM : IsAdditiveNoise 𝓕 S T M P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (ξ : X → ℝ) :
    ∫ ω, Complex.exp (((∑ x, ξ x * (M t ω - M s ω) x : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (((-(1 / 2) * ∑ x, ∑ y, ξ x * (Matrix.of fun x y => ∫ u in s..t, S u x y) x y * ξ y : ℝ)) : ℂ) := by
  have hi (x y : X) : IntervalIntegrable (fun u => ξ x * S u x y * ξ y) volume s t :=
    ((intervalIntegrable_entry hS hs hst ht x y).const_mul _).mul_const _
  have h := hM.charFun s t hs hst ht ξ
  have hi' (x : X) : IntervalIntegrable (fun u => ∑ y, ξ x * S u x y * ξ y) volume s t := by
    convert IntervalIntegrable.sum Finset.univ fun y _ => hi x y using 1
    ext u
    simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun x _ => hi' x] at h
  simp only [Pi.sub_apply, Matrix.of_apply]
  rw [h]
  have he : ∑ x, ∫ u in s..t, ∑ y, ξ x * S u x y * ξ y = ∑ x, ∑ y, ξ x * (∫ u in s..t, S u x y) * ξ y := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => hi x y]
    exact Finset.sum_congr rfl fun y _ => by rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [he]

public theorem noise_measurable (hM : IsAdditiveNoise 𝓕 S T M P) {t : ℝ} (ht : t ∈ Icc 0 T) : Measurable (M t) :=
  (hM.measurable t ht).mono (𝓕.le t) le_rfl

private theorem single_apply [DecidableEq X] (x : X) (v : X → ℝ) : ∑ y, (Pi.single x 1 : X → ℝ) y * v y = v x := by
  simp [Pi.single_apply]

private theorem bilin_single [DecidableEq X] (x y : X) (A : X → X → ℝ) :
    ∑ a, ∑ b, (Pi.single x 1 : X → ℝ) a * A a b * (Pi.single y 1 : X → ℝ) b = A x y := by
  simp [Pi.single_apply]

variable [IsProbabilityMeasure P]

/-- The increments have mean zero. -/
public theorem noise_mean (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hM : IsAdditiveNoise 𝓕 S T M P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x : X) : ∫ ω, (M t ω - M s ω) x ∂P = 0 := by
  classical
  have mg : Measurable fun ω => M t ω - M s ω := (noise_measurable hM ⟨hs.trans hst, ht⟩).sub (noise_measurable hM ⟨hs, hst.trans ht⟩)
  simpa only [single_apply] using (linear_moments mg (noise_charFun hS hM hs hst ht) (Pi.single x 1)).1

/-- The covariance of the increments. -/
public theorem noise_cov (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hM : IsAdditiveNoise 𝓕 S T M P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (x y : X) :
    ∫ ω, (M t ω - M s ω) x * (M t ω - M s ω) y ∂P = ((∫ u in s..t, S u x y) + ∫ u in s..t, S u y x) / 2 := by
  classical
  have mg : Measurable fun ω => M t ω - M s ω := (noise_measurable hM ⟨hs.trans hst, ht⟩).sub (noise_measurable hM ⟨hs, hst.trans ht⟩)
  have hl := linear_moments mg (noise_charFun hS hM hs hst ht)
  obtain ⟨-, hx, ix, -⟩ := hl (Pi.single x 1)
  obtain ⟨-, hy, iy, -⟩ := hl (Pi.single y 1)
  obtain ⟨-, hxy, -, -⟩ := hl (Pi.single x 1 + Pi.single y 1)
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, single_apply, bilin_single, Matrix.of_apply, mul_add] at hx hy hxy ix iy
  have h2 : ∫ ω, ((M t ω - M s ω) x + (M t ω - M s ω) y) ^ 2 ∂P = (∫ ω, (M t ω - M s ω) x ^ 2 ∂P) + 2 * (∫ ω, (M t ω - M s ω) x * (M t ω - M s ω) y ∂P) +
      ∫ ω, (M t ω - M s ω) y ^ 2 ∂P := by
    have i2 : Integrable (fun ω => 2 * ((M t ω - M s ω) x * (M t ω - M s ω) y)) P := (ix.integrable_mul iy).const_mul 2
    have i3 : Integrable (fun ω => (M t ω - M s ω) x ^ 2 + 2 * ((M t ω - M s ω) x * (M t ω - M s ω) y)) P := ix.integrable_sq.add i2
    rw [← integral_const_mul, ← integral_add ix.integrable_sq i2, ← integral_add i3 iy.integrable_sq]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  rw [hxy, hx, hy] at h2
  linarith

/-- The normalised increments have bounded moments. -/
public theorem noise_moments (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Icc 0 T)) (hM : IsAdditiveNoise 𝓕 S T M P) :
    BddMoments P {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T} (fun q ω => (√(q.2 - q.1))⁻¹ • (M q.2 ω - M q.1 ω)) := by
  classical
  have mg (q : ℝ × ℝ) (hq : q ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T}) : Measurable fun ω => M q.2 ω - M q.1 ω :=
    (noise_measurable hM ⟨hq.1.trans hq.2.1.le, hq.2.2⟩).sub (noise_measurable hM ⟨hq.1, hq.2.1.le.trans hq.2.2⟩)
  have mc (x : X) (q : ℝ × ℝ) (hq : q ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T}) :
      Measurable fun ω => ‖(√(q.2 - q.1))⁻¹ * (M q.2 ω - M q.1 ω) x‖ := (((measurable_pi_apply x).comp (mg q hq)).const_mul _).norm
  have hc (x : X) : BddMoments P {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ T} (fun q ω => ‖(√(q.2 - q.1))⁻¹ * (M q.2 ω - M q.1 ω) x‖) := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS x x)
    intro p
    refine ⟨√B ^ p * ∫ x, ‖x‖ ^ p ∂gaussianReal 0 1, ?_⟩
    rintro ⟨s, t⟩ ⟨hs, hst, ht⟩
    simp only at hs hst ht ⊢
    have h := (linear_moments (mg (s, t) ⟨hs, hst, ht⟩) (noise_charFun hS hM hs hst.le ht) (Pi.single x 1)).2.2.2 p
    simp only [bilin_single, single_apply, Matrix.of_apply] at h
    have h0 : 0 < t - s := sub_pos.2 hst
    have hA : ∫ u in s..t, S u x x ≤ B * (t - s) := by
      have hn : ‖∫ u in s..t, S u x x‖ ≤ B * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [uIoc_of_le hst.le] at hu
        exact hB u ⟨hs.trans hu.1.le, hu.2.trans ht⟩
      rw [abs_of_pos h0, Real.norm_eq_abs] at hn
      exact (le_abs_self _).trans hn
    simp only [norm_mul, norm_norm, mul_pow]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul, h.2, ← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ p) (integral_nonneg fun x => by positivity)
    rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (Real.sqrt_pos.2 h0), ← Real.sqrt_mul h0.le, mul_comm (t - s)]
    exact Real.sqrt_le_sqrt hA
  refine (BddMoments.sum Finset.univ (fun x _ => hc x) fun x _ q hq => (mc x q hq).aestronglyMeasurable).mono
    (fun q hq => ((mg q hq).const_smul (√(q.2 - q.1))⁻¹).aestronglyMeasurable) fun q _ => ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => norm_nonneg _), pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun x _ => norm_nonneg _)]
  exact fun x => Finset.single_le_sum (f := fun x => ‖(√(q.2 - q.1))⁻¹ * (M q.2 ω - M q.1 ω) x‖) (fun y _ => norm_nonneg _) (Finset.mem_univ x)

end Phi44Eps.Proofs.MeanIto
