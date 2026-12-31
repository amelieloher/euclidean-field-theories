module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Killing
public import KPZ.Proofs.Foundations.Flow.InterpolationMain.Comparison

/-!
# Uniform killing estimates

The time-integrated covariance rate changes by order of the step length.
Its exponential has a quadratic remainder after subtracting the first-order
term.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω I : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {k : ℕ}

public theorem killing_moment_family (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)]
    (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K T : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hst : ∀ i, s i ≤ t i) (ht : ∀ i, t i ≤ T) :
    let E := killing η d v ξ μ θ
    let Q := killingRate η d v ξ μ θ
    MomentBound P (E ∘ t) (fun _ => 1) ∧
    MomentBound P (Q ∘ t) (fun _ => 1) ∧
    MomentBound P (fun i ω => E (t i) ω - E (s i) ω)
      (fun i => ENNReal.ofReal (Real.sqrt (t i - s i))) ∧
    MomentBound P (fun i ω => E (t i) ω - E (s i) ω +
      E (s i) ω * ∫ r in s i..t i, Q r ω)
      (fun i => ENNReal.ofReal ((t i - s i) ^ 2)) := by
  intro E Q
  let L : ℝ := (∑ a, ‖θ a‖) * K
  have hL : 0 ≤ L := mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hK
  let E' (p : ℝ × Ω) := E p.1 p.2
  let Q' (p : ℝ × Ω) := Q p.1 p.2
  have hmE : Measurable E' := measurable_killing μ θ hw hc hK hcb
  have hmQ : Measurable Q' := measurable_killingRate μ θ hw hc
  have hE (r : ℝ) : Measurable (E r) := by
    change Measurable (E' ∘ Prod.mk r)
    exact hmE.comp measurable_prodMk_left
  have hQ (r : ℝ) : Measurable (Q r) := by
    change Measurable (Q' ∘ Prod.mk r)
    exact hmQ.comp measurable_prodMk_left
  have hQω (ω : Ω) : Measurable (fun r => Q r ω) := by
    change Measurable (Q' ∘ fun r => (r, ω))
    exact hmQ.comp measurable_prodMk_right
  have hI (i : I) : Measurable (fun ω => ∫ r in s i..t i, Q r ω) := by
    rw [show (fun ω => ∫ r in s i..t i, Q r ω) =
        (fun ω => ∫ r, Q r ω ∂volume.restrict (Ioc (s i) (t i))) by
      funext ω; exact intervalIntegral.integral_of_le (hst i)]
    exact (hmQ.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hb (r : ℝ) (ω : Ω) : ‖Q r ω‖ ≤ L :=
    killingRate_bound μ θ hw hc hK hcb r ω
  have h (i : I) (ω : Ω) := killing_time_bounds (hQω ω) hL (fun r => hb r ω)
    (hs i) (hst i) (ht i)
  have he (r : ℝ) (ω : Ω) : E r ω = Real.exp (-(∫ z in (0 : ℝ)..r, Q z ω)) :=
    killing_eq_exp μ θ hw hc hK hcb r ω
  refine ⟨MomentBound.bounded (fun i => (hE (t i)).aestronglyMeasurable)
      (C := (Real.exp (L * T)).toNNReal) ?_,
    MomentBound.bounded (fun i => (hQ (t i)).aestronglyMeasurable) (C := L.toNNReal) ?_,
    MomentBound.bounded (fun i => ((hE (t i)).sub (hE (s i))).aestronglyMeasurable)
      (C := (Real.exp (L * T) * L * Real.sqrt T).toNNReal) ?_,
    MomentBound.bounded (fun i => (((hE (t i)).sub (hE (s i))).add
      ((hE (s i)).mul (hI i))).aestronglyMeasurable)
      (C := (Real.exp (2 * L * T) * L ^ 2).toNNReal) ?_⟩
  · intro i
    refine ae_of_all _ fun ω => ?_
    change ‖E (t i) ω‖ₑ ≤ _ * 1
    rw [mul_one, ENNReal.ofNNReal_toNNReal, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [he]; exact (h i ω).1)
  · intro i
    refine ae_of_all _ fun ω => ?_
    change ‖Q (t i) ω‖ₑ ≤ _ * 1
    rw [mul_one, ENNReal.ofNNReal_toNNReal, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb _ _)
  · intro i
    refine ae_of_all _ fun ω => ?_
    rw [ENNReal.ofNNReal_toNNReal, ← ofReal_norm, ← ENNReal.ofReal_mul' (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simp only [he]
    exact (h i ω).2.1.trans ((mul_le_mul_of_nonneg_left (length_le_sqrt (hs i) (hst i) (ht i))
      (mul_nonneg (Real.exp_nonneg _) hL)).trans_eq (mul_assoc _ _ _).symm)
  · intro i
    refine ae_of_all _ fun ω => ?_
    rw [ENNReal.ofNNReal_toNNReal, ← ofReal_norm, ← ENNReal.ofReal_mul' (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simp only [he]; exact (h i ω).2.2)

end KPZ.Foundations.InterpolationMain
