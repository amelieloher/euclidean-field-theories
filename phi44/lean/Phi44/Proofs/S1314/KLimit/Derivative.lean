module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Passing the integrated correlation identity to the limit

The argument of Lemma 13.3 (i), paper line 4539, includes the derivative
at zero by working throughout on the nonnegative half-line.
-/

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Phi44.Proofs.KLimit

/-- Uniform convergence of continuous right derivatives on bounded intervals
passes the derivative identity to the pointwise limit. -/
public theorem hasDerivWithinAt_of_kernel_limit {f d : ℕ → ℝ → ℝ} {F D : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → Tendsto (fun n => f n t) atTop (𝓝 (F t)))
    (hd : ∀ T, 0 ≤ T → TendstoUniformlyOn d D atTop (Icc 0 T))
    (hc : ∀ n, ContinuousOn (d n) (Ici 0))
    (hderiv : ∀ n t, 0 ≤ t → HasDerivWithinAt (f n) (d n t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt F (D t) (Ici 0) t := by
  have hD : ContinuousOn D (Ici 0) := by
    intro x hx
    have hu := (hd (x + 1) (by linarith [mem_Ici.mp hx])).continuousOn
      (Filter.Eventually.of_forall fun n => (hc n).mono Icc_subset_Ici_self).frequently
    exact (hu x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one x)))
  have hint {b : ℝ} (hb : 0 ≤ b) (g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0)) :
      IntervalIntegrable g volume 0 b :=
    (hg.mono (by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self)).intervalIntegrable
  have hidentity (b : ℝ) (hb : 0 ≤ b) :
      F b = F 0 + ∫ s in (0 : ℝ)..b, D s := by
    have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..b, d n s) atTop
        (𝓝 (∫ s in (0 : ℝ)..b, D s)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hδ : 0 < ε / (b + 1) := div_pos hε (by linarith)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hd b hb) _ hδ] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint hb _ (hc n)) (hint hb _ hD)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (b + 1)) ?_).trans_lt ?_
      · intro x hx
        rw [uIoc_of_le hb] at hx
        simpa [dist_eq_norm, norm_sub_rev] using (hn x (Ioc_subset_Icc_self hx)).le
      · rw [sub_zero, abs_of_nonneg hb]
        calc
          ε / (b + 1) * b < ε / (b + 1) * (b + 1) :=
            mul_lt_mul_of_pos_left (lt_add_one b) hδ
          _ = ε := div_mul_cancel₀ _ (by positivity)
    have hfinite n : (∫ s in (0 : ℝ)..b, d n s) = f n b - f n 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb
        (fun y hy => (hderiv n y hy.1).continuousWithinAt.mono Icc_subset_Ici_self)
        (fun y hy => (hderiv n y hy.1.le).mono (fun _ hz => hy.1.le.trans hz.le)) (hint hb _ (hc n))
    simp_rw [hfinite] at hlim
    have he := tendsto_nhds_unique ((hf b hb).sub (hf 0 le_rfl)) hlim
    linarith
  have hprimitive : HasDerivWithinAt (fun b => ∫ s in (0 : ℝ)..b, D s) (D t) (Ici 0) t := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0)
        (hint le_rfl _ hD)
        ((hD.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
        ((hD 0 le_rfl).mono Ioi_subset_Ici_self)
    · have hmem : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht'
      have hmeas := hD.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ici t
      rw [nhdsWithin_eq_nhds.mpr hmem] at hmeas
      exact (intervalIntegral.integral_hasStrictDerivAt_right
        (hint ht _ hD) hmeas ((hD t ht).continuousAt hmem)).hasDerivAt.hasDerivWithinAt
  exact (hprimitive.const_add (F 0)).congr (fun b hb => hidentity b hb) (hidentity t ht)

end Phi44.Proofs.KLimit
