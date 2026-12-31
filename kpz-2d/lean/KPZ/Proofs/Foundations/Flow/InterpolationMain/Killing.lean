module

public import KPZ.Defs.PathFunctionals
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TimeIntegral
import KPZ.Proofs.Foundations.Flow.Interpolation.Mass

/-!
# Killing by the normalized pair covariance

The covariance rate is bounded by the covariance of two coincident paths.
Its time integral gives a bounded killing factor and a first-order expansion.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ} {k : ℕ}

@[expose] public noncomputable def killingRate (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (μ : Fin k → Measure Path) (θ : Fin k → ℝ)
    (t : ℝ) (ω : Ω) : ℝ :=
  ∑ a, θ a * pairAt η d v ξ t (μ a) (μ a) ω / massAt η d v ξ t (μ a) ω ^ 2

public theorem measurable_killingRate (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)]
    (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) :
    Measurable (fun p : ℝ × Ω => killingRate η d v ξ μ θ p.1 p.2) :=
  Finset.measurable_sum _ fun a _ =>
    (measurable_const.mul (InterpolationProof.measurable_pair (μ a) (μ a) hw hc)).div
      ((InterpolationProof.measurable_mass (μ a) hw).pow_const 2)

private theorem normalized_pair_bound (μ : Measure Path) [IsFiniteMeasure μ]
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (t : ℝ) (ω : Ω) :
    ‖pairAt η d v ξ t μ μ ω / massAt η d v ξ t μ ω ^ 2‖ ≤ K := by
  have hn : 0 ≤ massAt η d v ξ t μ ω := integral_nonneg fun _ => Real.exp_nonneg _
  rcases hn.eq_or_lt with h | h
  · simp [← h, hK]
  · let f (X : Path) : (ℝ × Path) × Ω := ((t, X), ω)
    have hf : Measurable f := (measurable_const.prodMk measurable_id).prodMk measurable_const
    let W (p : (ℝ × Path) × Ω) := weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2
    have hW : Measurable W := hw
    have hm := hW.comp hf
    obtain ⟨hb₀, hb⟩ := InterpolationProof.pair_bounds μ t ω K hc hcb hm h
    rw [Real.norm_of_nonneg (div_nonneg hb₀ (sq_nonneg _))]
    exact (div_le_iff₀ (pow_pos h _)).2 hb

public theorem killingRate_bound (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)]
    (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (t : ℝ) (ω : Ω) :
    ‖killingRate η d v ξ μ θ t ω‖ ≤ (∑ a, ‖θ a‖) * K := by
  rw [killingRate, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left (normalized_pair_bound (μ a) hw hc hK hcb t ω) (norm_nonneg _)

public theorem killing_eq_exp (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)]
    (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    (t : ℝ) (ω : Ω) :
    killing η d v ξ μ θ t ω = Real.exp (-(∫ r in (0 : ℝ)..t, killingRate η d v ξ μ θ r ω)) := by
  have hi (a : Fin k) : IntervalIntegrable (fun r =>
      pairAt η d v ξ r (μ a) (μ a) ω / massAt η d v ξ r (μ a) ω ^ 2) volume 0 t :=
    intervalIntegrable_bounded
      (((InterpolationProof.measurable_pair (μ a) (μ a) hw hc).div
        ((InterpolationProof.measurable_mass (μ a) hw).pow_const 2)).comp measurable_prodMk_right)
      (fun r _ => normalized_pair_bound (μ a) hw hc hK hcb r ω)
  unfold killing killingRate
  congr 2
  simp_rw [mul_div_assoc, intervalIntegral.integral_finsetSum fun a _ => (hi a).const_mul _,
    intervalIntegral.integral_const_mul]

public theorem measurable_killing (μ : Fin k → Measure Path) [∀ a, IsFiniteMeasure (μ a)]
    (θ : Fin k → ℝ)
    (hw : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2))
    (hc : Measurable (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hcb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K) :
    Measurable (fun p : ℝ × Ω => killing η d v ξ μ θ p.1 p.2) := by
  simp_rw [killing_eq_exp μ θ hw hc hK hcb]
  exact (measurable_timeIntegral (measurable_killingRate μ θ hw hc)).neg.exp

/-- On a bounded time interval, exponentiating a time-integrated bounded rate gives
a bounded factor, a linear increment estimate and a quadratic expansion error. -/
public theorem killing_time_bounds {q : ℝ → ℝ} (hq : Measurable q)
    {L s t T : ℝ} (hL : 0 ≤ L) (hb : ∀ r, ‖q r‖ ≤ L)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    let E := fun u => Real.exp (-(∫ r in (0 : ℝ)..u, q r))
    let J := ∫ r in s..t, q r
    ‖E t‖ ≤ Real.exp (L * T) ∧
    ‖E t - E s‖ ≤ Real.exp (L * T) * L * (t - s) ∧
    ‖E t - E s + E s * J‖ ≤ Real.exp (2 * L * T) * L ^ 2 * (t - s) ^ 2 := by
  intro E J
  have hqI (a b : ℝ) : IntervalIntegrable q volume a b :=
    intervalIntegrable_bounded hq (fun r _ => hb r)
  have he (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) :
      ‖∫ u in (0 : ℝ)..r, q u‖ ≤ L * T := by
    simpa only [sub_zero] using (norm_step_integral hr (fun u _ => hb u)).trans
      (mul_le_mul_of_nonneg_left (show r - 0 ≤ T by simpa using hrT) hL)
  have harg (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) :
      -(∫ u in (0 : ℝ)..r, q u) ≤ L * T :=
    (neg_le_abs _).trans (he r hr hrT)
  have hJ : ‖J‖ ≤ L * (t - s) := norm_step_integral hst (fun u _ => hb u)
  have hJT : ‖J‖ ≤ L * T :=
    hJ.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  have hsum : (∫ r in (0 : ℝ)..t, q r) = (∫ r in (0 : ℝ)..s, q r) + J :=
    (intervalIntegral.integral_add_adjacent_intervals (hqI 0 s) (hqI s t)).symm
  have hE (r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T) : ‖E r‖ ≤ Real.exp (L * T) := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (harg r hr hrT)
  refine ⟨hE t (hs.trans hst) ht, ?_, ?_⟩
  · have h := exp_increment (harg s hs (hst.trans ht)) (harg t (hs.trans hst) ht)
    rw [hsum, show -((∫ r in (0 : ℝ)..s, q r) + J) - -(∫ r in (0 : ℝ)..s, q r) = -J by ring,
      norm_neg] at h
    dsimp only [E]
    rw [hsum]
    exact h.trans ((mul_le_mul_of_nonneg_left hJ (Real.exp_nonneg _)).trans_eq
      (mul_assoc _ _ _).symm)
  · have hEt : E t = E s * Real.exp (-J) := by
      dsimp only [E]
      rw [hsum, neg_add, Real.exp_add]
    rw [hEt, show E s * Real.exp (-J) - E s + E s * J =
      E s * (Real.exp (-J) - 1 - (-J)) by ring, norm_mul]
    have h := exp_taylor_error (-J)
    rw [norm_neg] at h
    calc
      _ ≤ Real.exp (L * T) * (Real.exp ‖J‖ * ‖J‖ ^ 2) :=
        mul_le_mul (hE s hs (hst.trans ht)) h (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp (L * T) * (Real.exp (L * T) * (L * (t - s)) ^ 2) := by
        gcongr
      _ = _ := by
        rw [show 2 * L * T = L * T + L * T by ring, Real.exp_add, mul_pow]
        ring

end KPZ.Foundations.InterpolationMain
