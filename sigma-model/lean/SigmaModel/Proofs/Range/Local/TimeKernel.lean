module

public import SigmaModel.Statements.Bg.Oper.WaveCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sine integral of Step 1 (P2:L6512–L6518, L6530–L6534)

For a law `η` of a bounded nonnegative time `S`, the measure `retarded η M K` on the times `u ≤ S`
has the density `E[1_{u ≤ S} K(S - u)]`. With `K = cosh(α·)` and `K = α sinh(α·)` this gives the sine
and the cosine weights of the filter. The two integrations by parts are `kernel_shifted` and
`kernel_moment`.
-/

public section

open MeasureTheory Set
open scoped NNReal

namespace SigmaModel.RangeLocal

open Bg

theorem hasDerivAt_waveSine (r : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun u => waveSine r u) (Real.cos (t * √(r : ℝ))) t := by
  by_cases h : (r : ℝ) = 0
  · simpa [waveSine, h] using hasDerivAt_id' t
  · have hz : √(r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne r.2 (Ne.symm h))
    simp only [waveSine, h, ↓reduceIte]
    refine (((hasDerivAt_id t).mul_const (√(r : ℝ))).sin.div_const _).congr_deriv ?_
    simp only [id]
    field_simp

theorem hasDerivAt_cos_sqrt (r : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun u => Real.cos (u * √(r : ℝ))) (-((r : ℝ) * waveSine r t)) t := by
  refine (((hasDerivAt_id t).mul_const (√(r : ℝ))).cos).congr_deriv ?_
  by_cases h : (r : ℝ) = 0
  · simp [h]
  · have hz : √(r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne r.2 (Ne.symm h))
    simp only [waveSine, h, ↓reduceIte, id]
    field_simp
    rw [Real.sq_sqrt (show (0 : ℝ) ≤ r from r.2)]
    ring

theorem continuous_waveSine_time (r : ℝ≥0) : Continuous fun u => waveSine r u :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_waveSine r t).continuousAt

private theorem hasDerivAt_cosh_back (a s u : ℝ) :
    HasDerivAt (fun u => Real.cosh (a * (s - u))) (-(a * Real.sinh (a * (s - u)))) u := by
  have h : HasDerivAt (fun u : ℝ => a * (s - u)) (-a) u := by
    simpa using ((hasDerivAt_id u).const_sub s).const_mul a
  exact h.cosh.congr_deriv (by ring)

private theorem hasDerivAt_sinh_back (a s u : ℝ) :
    HasDerivAt (fun u => Real.sinh (a * (s - u))) (-(a * Real.cosh (a * (s - u)))) u := by
  have h : HasDerivAt (fun u : ℝ => a * (s - u)) (-a) u := by
    simpa using ((hasDerivAt_id u).const_sub s).const_mul a
  exact h.sinh.congr_deriv (by ring)

/-- Two integrations by parts, P2:L6512–L6518. -/
theorem kernel_shifted (a s : ℝ) (r : ℝ≥0) :
    ((r : ℝ) + a ^ 2) * ∫ u in (0 : ℝ)..s, Real.cosh (a * (s - u)) * waveSine r u =
      Real.cosh (a * s) - Real.cos (s * √(r : ℝ)) := by
  have hc := continuous_waveSine_time r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := fun u => -(Real.cosh (a * (s - u)) * Real.cos (u * √(r : ℝ))) -
      a * Real.sinh (a * (s - u)) * waveSine r u)
    (f' := fun u => ((r : ℝ) + a ^ 2) * (Real.cosh (a * (s - u)) * waveSine r u))
    (fun u _ => by
      refine (((hasDerivAt_cosh_back a s u).mul (hasDerivAt_cos_sqrt r u)).neg.sub
        (((hasDerivAt_sinh_back a s u).const_mul a).mul (hasDerivAt_waveSine r u))).congr_deriv ?_
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  have h0 : waveSine r 0 = 0 := by simp [waveSine]
  simp [h0]
  ring

/-- One integration by parts, P2:L6530–L6532. -/
theorem kernel_moment (a s : ℝ) (r : ℝ≥0) :
    (r : ℝ) * ∫ u in (0 : ℝ)..s, Real.cosh (a * (s - u)) * waveSine r u =
      Real.cosh (a * s) - Real.cos (s * √(r : ℝ)) -
        ∫ u in (0 : ℝ)..s, a * Real.sinh (a * (s - u)) * Real.cos (u * √(r : ℝ)) := by
  have hc := continuous_waveSine_time r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (f := fun u => -(Real.cosh (a * (s - u)) * Real.cos (u * √(r : ℝ))))
    (f' := fun u => (r : ℝ) * (Real.cosh (a * (s - u)) * waveSine r u) +
      a * Real.sinh (a * (s - u)) * Real.cos (u * √(r : ℝ)))
    (fun u _ => by
      refine (((hasDerivAt_cosh_back a s u).mul (hasDerivAt_cos_sqrt r u)).neg).congr_deriv ?_
      ring)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h
  rw [eq_sub_iff_add_eq, h]
  simp
  ring

/-- The weight `E[1_{u ≤ S} K(S - u)]` on the times `0 < u ≤ M`, for `S` with law `η`. -/
noncomputable def retarded (η : Measure ℝ) (M : ℝ) (K : ℝ → ℝ) : Measure ℝ :=
  ((η.prod (volume.restrict (Ioc 0 M))).withDensity fun z =>
    ENNReal.ofReal (if z.2 ≤ z.1 then K (z.1 - z.2) else 0)).map Prod.snd

section Retarded

variable {η : Measure ℝ} {M : ℝ} {K : ℝ → ℝ}

private theorem measurable_weight (hK : Continuous K) :
    Measurable fun z : ℝ × ℝ => if z.2 ≤ z.1 then K (z.1 - z.2) else 0 :=
  Measurable.ite (measurableSet_le measurable_snd measurable_fst) (by fun_prop) measurable_const

theorem retarded_ae : ∀ᵐ u ∂retarded η M K, u ∈ Ioc (0 : ℝ) M := by
  refine (ae_map_iff (by fun_prop) (measurableSet_Ioc (a := (0 : ℝ)) (b := M))).2 ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h : ∀ᵐ u ∂volume.restrict (Ioc 0 M), u ∈ Ioc (0 : ℝ) M := ae_restrict_mem measurableSet_Ioc
  exact Measure.quasiMeasurePreserving_snd.ae h

private theorem weight_bound [SFinite η] (hη : ∀ᵐ s ∂η, s ∈ Icc 0 M) (hK : Continuous K) :
    ∃ B : ℝ, ∀ᵐ z ∂η.prod (volume.restrict (Ioc 0 M)),
      ‖if z.2 ≤ z.1 then K (z.1 - z.2) else 0‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hK.continuousOn
  have h1 : ∀ᵐ z ∂η.prod (volume.restrict (Ioc 0 M)), z.1 ∈ Icc 0 M :=
    Measure.quasiMeasurePreserving_fst.ae hη
  have h2 : ∀ᵐ z ∂η.prod (volume.restrict (Ioc 0 M)), z.2 ∈ Ioc 0 M :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨max B 0, ?_⟩
  filter_upwards [h1, h2] with z h1 h2
  split_ifs with h
  · exact (hB _ ⟨by linarith, by linarith [h1.2, h2.1]⟩).trans (le_max_left _ _)
  · simp

/-- Integration against the retarded weight. -/
theorem integral_retarded [IsProbabilityMeasure η] (hη : ∀ᵐ s ∂η, s ∈ Icc 0 M) (hK : Continuous K) (hpos : ∀ x, 0 ≤ x → 0 ≤ K x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    IsFiniteMeasure (retarded η M K) ∧
      Integrable (fun s => ∫ u in (0 : ℝ)..s, K (s - u) * f u) η ∧
      ∫ u, f u ∂retarded η M K = ∫ s, (∫ u in (0 : ℝ)..s, K (s - u) * f u) ∂η := by
  let ν := η.prod (volume.restrict (Ioc 0 M))
  let k : ℝ × ℝ → ℝ := fun z => if z.2 ≤ z.1 then K (z.1 - z.2) else 0
  have hk : Measurable k := measurable_weight hK
  have hk0 (z) : 0 ≤ k z := by
    change 0 ≤ if z.2 ≤ z.1 then K (z.1 - z.2) else 0
    split_ifs with h
    · exact hpos _ (sub_nonneg.2 h)
    · exact le_rfl
  obtain ⟨B, hB⟩ := weight_bound hη hK
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn hf.continuousOn
  have hki : Integrable k ν := Integrable.of_bound hk.aestronglyMeasurable B hB
  have h2 : ∀ᵐ z ∂ν, z.2 ∈ Ioc 0 M :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hkf : Integrable (fun z => k z * f z.2) ν := by
    refine Integrable.of_bound (hk.mul (hf.measurable.comp measurable_snd)).aestronglyMeasurable
      (max B 0 * max A 0) ?_
    filter_upwards [hB, h2] with z hz h2
    rw [norm_mul]
    exact mul_le_mul (hz.trans (le_max_left _ _)) ((hA _ ⟨h2.1.le, h2.2⟩).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  have hin : (fun s => ∫ u in Ioc 0 M, k (s, u) * f u) =ᵐ[η]
      fun s => ∫ u in (0 : ℝ)..s, K (s - u) * f u := by
    filter_upwards [hη] with s hs
    rw [intervalIntegral.integral_of_le hs.1]
    have hsub : Ioc 0 s ⊆ Ioc 0 M := Ioc_subset_Ioc_right hs.2
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1
    funext u
    by_cases hu : u ∈ Ioc 0 s
    · rw [indicator_of_mem (hsub hu), indicator_of_mem hu]
      simp [k, hu.2]
    · rw [indicator_of_notMem hu]
      by_cases hu' : u ∈ Ioc 0 M
      · rw [indicator_of_mem hu']
        have : ¬u ≤ s := fun h => hu ⟨hu'.1, h⟩
        simp [k, this]
      · rw [indicator_of_notMem hu']
  refine ⟨?_, hkf.integral_prod_left.congr hin, ?_⟩
  · have : IsFiniteMeasure (ν.withDensity fun z => ENNReal.ofReal (k z)) :=
      isFiniteMeasure_withDensity_ofReal hki.2
    exact Measure.isFiniteMeasure_map _ _
  · rw [retarded, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (by simp)]
    have he : (fun z : ℝ × ℝ => (ENNReal.ofReal (k z)).toReal • f z.2) = fun z => k z * f z.2 := by
      funext z
      rw [ENNReal.toReal_ofReal (hk0 z), smul_eq_mul]
    change ∫ z, (ENNReal.ofReal (k z)).toReal • f z.2 ∂ν = _
    rw [he, integral_prod _ hkf]
    exact integral_congr_ae hin

end Retarded

end SigmaModel.RangeLocal
