module

public import KPZ.Proofs.Sec05.Interval.Averaging
public import KPZ.Proofs.Sec05.Interval.Moments
public import KPZ.Proofs.Sec05.Interval.TimeWeight
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Averaging the sum of drift bounds

Each multiplier comparison term uses the time density from the square-root
singularity, while the energy term uses ordinary time.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Interval

public theorem average_envelope {H Ω ι : Type*} [MeasurableSpace H] [MeasurableSpace Ω]
    {μ : Measure H} {P : Measure Ω} [IsFiniteMeasure μ] [IsProbabilityMeasure P]
    {T p : ℝ} (hp : 1 ≤ p) (S : Finset ι) (ρ : ι → ℝ → ℝ≥0∞)
    (F : ι → ℝ × (H × Ω) → ℝ≥0∞)
    (hρ : ∀ j ∈ S, Measurable (ρ j)) (hF : ∀ j ∈ S, Measurable (F j))
    (M C : ι → ℝ≥0∞) (hM : ∀ j ∈ S, M j ≠ ⊤)
    (hmass : ∀ j ∈ S, ((volume.restrict (Ioo 0 T)).withDensity (ρ j)) univ ≤ M j)
    (hC : ∀ j ∈ S, ∀ t ∈ Ioo 0 T, eLpNorm' (fun q => F j (t,q)) p (μ.prod P) ≤ C j) :
    eLpNorm' (fun h => ∫⁻ t in Ioo 0 T, ∫⁻ ω, ∑ j ∈ S, ρ j t * F j (t,h,ω) ∂P) p μ ≤
      ∑ j ∈ S, M j * C j := by
  let ν := volume.restrict (Ioo (0 : ℝ) T)
  let W (j : ι) (h : H) := ∫⁻ t, ∫⁻ ω, F j (t,h,ω) ∂P ∂ν.withDensity (ρ j)
  have hW (j : ι) (hj : j ∈ S) : Measurable (W j) := by
    let : IsFiniteMeasure (ν.withDensity (ρ j)) := ⟨(hmass j hj).trans_lt (hM j hj).lt_top⟩
    exact ((hF j hj).comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'.lintegral_prod_right'
  have he (h : H) :
      (∫⁻ t, ∫⁻ ω, ∑ j ∈ S, ρ j t * F j (t,h,ω) ∂P ∂ν) = ∑ j ∈ S, W j h := by
    have hm (j : ι) (hj : j ∈ S) :
        Measurable (fun q : ℝ × Ω => F j (q.1,h,q.2)) :=
      (hF j hj).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have ht (t : ℝ) : (∫⁻ ω, ∑ j ∈ S, ρ j t * F j (t,h,ω) ∂P) =
        ∑ j ∈ S, ρ j t * ∫⁻ ω, F j (t,h,ω) ∂P := by
      have hmt (j : ι) (hj : j ∈ S) : Measurable (fun ω => F j (t,h,ω)) :=
        (hm j hj).comp measurable_prodMk_left
      rw [lintegral_finsetSum _ (fun j hj => (hmt j hj).const_mul (ρ j t))]
      exact Finset.sum_congr rfl fun j hj => lintegral_const_mul _
        (hmt j hj)
    simp_rw [ht]
    have hmi (j : ι) (hj : j ∈ S) : Measurable (fun t => ∫⁻ ω, F j (t,h,ω) ∂P) :=
      (hm j hj).lintegral_prod_right'
    refine (lintegral_finsetSum _ (fun j hj => (hρ j hj).mul (hmi j hj))).trans ?_
    exact Finset.sum_congr rfl fun j hj =>
      (lintegral_withDensity_eq_lintegral_mul ν (hρ j hj) (hm j hj).lintegral_prod_right').symm
  change eLpNorm' (fun h => ∫⁻ t, ∫⁻ ω, ∑ j ∈ S, ρ j t * F j (t,h,ω) ∂P ∂ν) p μ ≤ _
  simp_rw [he]
  refine (ennNorm_sum hp S W hW).trans (Finset.sum_le_sum fun j hj => ?_)
  let : IsFiniteMeasure (ν.withDensity (ρ j)) := ⟨(hmass j hj).trans_lt (hM j hj).lt_top⟩
  have ha : ∀ᵐ t ∂ν.withDensity (ρ j), t ∈ Ioo 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)
  exact (average_bound hp (hF j hj) (ha.mono fun t ht => hC j hj t ht)).trans
    (mul_le_mul_left (hmass j hj) _)

/-- Mass bounds for constant weights and for the derivative time weight. -/
public theorem weighted_time_le {T : ℝ} (hT : 0 ≤ T) (hT₁ : T ≤ 1) (C : ℝ≥0∞) (b : Bool) :
    ((volume.restrict (Ioo 0 T)).withDensity (fun t =>
      C * if b then ENNReal.ofReal (timeWeight T t) else 1)) univ ≤
      C * (if b then 3 else 1) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, mul_one, lintegral_const, Measure.restrict_apply_univ]
    rw [Real.volume_Ioo, sub_zero]
    exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal hT₁) C).trans_eq (by simp)
  | true =>
    simp only [ite_true, lintegral_const_mul _ (measurable_timeWeight T).ennreal_ofReal]
    exact mul_le_mul_right (by
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
        timeWeight_mass hT hT₁) _

end KPZ.Interval
