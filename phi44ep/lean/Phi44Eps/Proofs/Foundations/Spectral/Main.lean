module

public import Phi44Eps.Statements.Foundations.FndB.SpectralMeasure
import Phi44Eps.Proofs.Foundations.Semigroup.Main
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.Foundations.Spectral.Continuous
import Phi44Eps.Proofs.Foundations.Spectral.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Spectral measure and resolvent of the reversible diffusion

We represent the calculus of the unit resolvent by Riesz–Markov, then send
its positive coordinates to the energy half-line. The strong resolvent limit
gives the mass, and the implicit Euler limit gives the semigroup transform
(e.vol.spectral, line 5738). The normalized resolvent gives the multipliers
in e.vol.quadratic (line 5782), line 6179 and e.exist.slope (line 7588).
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal InnerProductSpace Topology CompactlySupported

namespace Phi44Eps.Proofs

namespace Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def coordinate : C(unitInterval, ℝ) :=
  (ContinuousMap.id ℝ).restrict unitInterval

private theorem resolvent_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (B : Matrix X X ℝ) (μ : Measure (X → ℝ)) :
    (Semigroup.resolventCLM B μ 1).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun f g => (Semigroup.inner_resolventCLM B one_pos g f).symm, fun f => ?_⟩
  let z : GraphSpace μ := WithLp.toLp 2 (f, 0)
  have h := (formGraph B μ 1).re_inner_starProjection_nonneg z
  change 0 ≤ ⟪(formGraph B μ 1).starProjection z, z⟫_ℝ at h
  rw [WithLp.prod_inner_apply] at h
  change 0 ≤ ⟪((formGraph B μ 1).starProjection z).fst, f⟫_ℝ +
    ⟪((formGraph B μ 1).starProjection z).snd, 0⟫_ℝ at h
  rw [inner_zero_right, add_zero] at h
  exact h

private theorem spectrum_subset {T : H →L[ℝ] H} (hT : T.IsPositive) (hN : ‖T‖ ≤ 1) :
    spectrum ℝ T ⊆ unitInterval := by
  intro x hx
  refine ⟨SpectrumRestricts.nnreal_iff.mp hT.spectrumRestricts x hx, ?_⟩
  exact (Real.le_norm_self _).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hN))

private def compactFunctional {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (f : H) : C_c(unitInterval, ℝ) →ₚ[ℝ] ℝ where
  toFun g := ⟪f, intervalCalc T hT hs g.toContinuousMap f⟫_ℝ
  map_add' g h := by
    change ⟪f, intervalCalc T hT hs (g.toContinuousMap + h.toContinuousMap) f⟫_ℝ = _
    rw [map_add, add_apply, inner_add_right]
  map_smul' c g := by
    change ⟪f, intervalCalc T hT hs (c • g.toContinuousMap) f⟫_ℝ = _
    rw [map_smul, smul_apply, real_inner_smul_right]
    rfl
  monotone' g h hgh := by
    have hh : 0 ≤ h.toContinuousMap - g.toContinuousMap := by
      intro y
      exact sub_nonneg.mpr (hgh y)
    have hpos := (intervalCalc_positive T hT hs hh).inner_nonneg_right f
    rw [map_sub, sub_apply, inner_sub_right] at hpos
    exact sub_nonneg.mp hpos

private def compactMeasure {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (f : H) : Measure unitInterval :=
  RealRMK.rieszMeasure (compactFunctional hT hs f)

private instance instSpectralCompactFinite {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (f : H) : IsFiniteMeasure (compactMeasure hT hs f) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (compactFunctional hT hs f)))

private theorem integral_compact {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)
    (hs : spectrum ℝ T ⊆ unitInterval) (f : H) (g : C(unitInterval, ℝ)) :
    ∫ y, g y ∂compactMeasure hT hs f = ⟪f, intervalCalc T hT hs g f⟫_ℝ :=
  RealRMK.integral_rieszMeasure (Λ := compactFunctional hT hs f)
    ⟨g, HasCompactSupport.of_compactSpace _⟩

private def denominator (κ : ℝ) : C(unitInterval, ℝ) := 1 + (κ - 1) • coordinate

private theorem denominator_pos {κ : ℝ} (hκ : 0 < κ) (y : unitInterval) :
    0 < denominator κ y := by
  change 0 < 1 + (κ - 1) * (y : ℝ)
  rcases y.property.1.eq_or_lt with hy | hy
  · rw [← hy, mul_zero, add_zero]
    exact zero_lt_one
  · nlinarith only [y.property.2, mul_pos hκ hy]

private def reciprocal (κ : ℝ) (hκ : 0 < κ) : C(unitInterval, ℝ) :=
  ⟨fun y => (denominator κ y)⁻¹, (denominator κ).continuous.inv₀
    (fun y => (denominator_pos hκ y).ne')⟩

private def kernel (κ : ℝ) (hκ : 0 < κ) : C(unitInterval, ℝ) :=
  (κ • coordinate) * reciprocal κ hκ

private theorem calculus_kernel {R : ℝ → H →L[ℝ] H}
    (hR : Semigroup.IsResolventFamily R) (hT : IsSelfAdjoint (R 1))
    (hs : spectrum ℝ (R 1) ⊆ unitInterval) {κ : ℝ} (hκ : 0 < κ) :
    intervalCalc (R 1) hT hs (kernel κ hκ) = R κ := by
  let F := intervalCalc (R 1) hT hs
  have hd : F (denominator κ) = 1 + (κ - 1) • R 1 := by
    rw [denominator, map_add, map_one, map_smul, coordinate, intervalCalc_id]
  have hi : denominator κ * reciprocal κ hκ = 1 := by
    ext y
    exact mul_inv_cancel₀ (denominator_pos hκ y).ne'
  have hid := hR.identity κ 1 hκ one_pos
  rw [one_smul] at hid
  have hm : R κ * F (denominator κ) = κ • R 1 := by
    rw [hd, mul_add, mul_one, mul_smul_comm, ← neg_sub (1 : ℝ) κ, neg_smul,
      ← sub_eq_add_neg, ← hid]
    abel
  change F (kernel κ hκ) = _
  calc
    F (kernel κ hκ) = (κ • R 1) * F (reciprocal κ hκ) := by
      rw [kernel, map_mul, map_smul, coordinate, intervalCalc_id]
    _ = R κ * F (denominator κ * reciprocal κ hκ) := by rw [← hm, map_mul, mul_assoc]
    _ = R κ := by rw [hi, map_one, mul_one]

private def energy (y : unitInterval) : ℝ := (y : ℝ)⁻¹ - 1

private theorem measurable_energy : Measurable energy := by
  unfold energy
  fun_prop

private def positiveCoordinate : Set unitInterval := {y | 0 < (y : ℝ)}

private theorem measurableSet_positiveCoordinate : MeasurableSet positiveCoordinate :=
  measurableSet_lt measurable_const measurable_subtype_coe

private theorem energy_nonneg (y : unitInterval) (hy : y ∈ positiveCoordinate) :
    0 ≤ energy y :=
  sub_nonneg.mpr ((one_le_inv₀ hy).mpr y.property.2)

private def energyMeasure (m : Measure unitInterval) : Measure ℝ :=
  (m.restrict positiveCoordinate).map energy

private theorem energyMeasure_support (m : Measure unitInterval) : energyMeasure m (Iio 0) = 0 := by
  rw [energyMeasure, Measure.map_apply measurable_energy measurableSet_Iio,
    Measure.restrict_apply (measurable_energy measurableSet_Iio)]
  have he : energy ⁻¹' Iio 0 ∩ positiveCoordinate = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact (not_lt_of_ge (energy_nonneg y hy.2)) hy.1
  rw [he, measure_empty]

private theorem kernel_energy {κ : ℝ} (hκ : 0 < κ) (y : unitInterval)
    (hy : y ∈ positiveCoordinate) : κ / (energy y + κ) = kernel κ hκ y := by
  have hy' : 0 < (y : ℝ) := hy
  have hp := add_pos_of_nonneg_of_pos (energy_nonneg y hy) hκ
  have hd := denominator_pos hκ y
  change 0 < (y : ℝ)⁻¹ - 1 + κ at hp
  change 0 < 1 + (κ - 1) * (y : ℝ) at hd
  change κ / ((y : ℝ)⁻¹ - 1 + κ) =
    (κ * (y : ℝ)) * (1 + (κ - 1) * (y : ℝ))⁻¹
  field_simp [hy'.ne', hp.ne', hd.ne']
  ring

private theorem integral_energy_power {R : ℝ → H →L[ℝ] H}
    (hR : Semigroup.IsResolventFamily R) (hT : IsSelfAdjoint (R 1))
    (hs : spectrum ℝ (R 1) ⊆ unitInterval) (f : H) {κ : ℝ} (hκ : 0 < κ)
    {n : ℕ} (hn : 0 < n) :
    ∫ u, (κ / (u + κ)) ^ n ∂energyMeasure (compactMeasure hT hs f) =
      ⟪f, (R κ ^ n) f⟫_ℝ := by
  have hm : Measurable (fun u : ℝ => (κ / (u + κ)) ^ n) := by fun_prop
  rw [energyMeasure, integral_map measurable_energy.aemeasurable hm.aestronglyMeasurable,
    ← integral_indicator measurableSet_positiveCoordinate]
  have he : (positiveCoordinate.indicator fun y => (κ / (energy y + κ)) ^ n) =
      fun y => (kernel κ hκ ^ n) y := by
    funext y
    rw [ContinuousMap.pow_apply]
    by_cases hy : y ∈ positiveCoordinate
    · rw [indicator_of_mem hy, kernel_energy hκ y hy]
    · have hzero : (y : ℝ) = 0 := le_antisymm (not_lt.mp hy) y.property.1
      have hk : kernel κ hκ y = 0 := by
        change (κ * (y : ℝ)) * (denominator κ y)⁻¹ = 0
        rw [hzero, mul_zero, zero_mul]
      rw [indicator_of_notMem hy, hk, zero_pow hn.ne']
  rw [he, integral_compact, map_pow, calculus_kernel hR hT hs hκ]

private theorem ae_nonneg {σ : Measure ℝ} (hσ : σ (Iio 0) = 0) :
    ∀ᵐ u ∂σ, 0 ≤ u := by
  apply ae_iff.mpr
  rw [show {u : ℝ | ¬0 ≤ u} = Iio 0 by ext u; simp only [mem_ofPred_eq, not_le, mem_Iio]]
  exact hσ

private theorem screen_bounds {u κ : ℝ} (hu : 0 ≤ u) (hκ : 0 < κ) :
    0 ≤ κ / (u + κ) ∧ κ / (u + κ) ≤ 1 :=
  ⟨div_nonneg hκ.le (add_nonneg hu hκ.le),
    (div_le_one (add_pos_of_nonneg_of_pos hu hκ)).mpr (le_add_of_nonneg_left hu)⟩

private theorem screen_integrable (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : σ (Iio 0) = 0) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    Integrable (fun u => (κ / (u + κ)) ^ n) σ := by
  have hm : Measurable (fun u : ℝ => (κ / (u + κ)) ^ n) := by fun_prop
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_nonneg hσ] with u hu
  obtain ⟨hl, hh⟩ := screen_bounds hu hκ
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl _)]
  exact pow_le_one₀ hl hh

private theorem screen_mass_limit (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0) :
    Tendsto (fun κ : ℝ => ∫ u, κ / (u + κ) ∂σ) atTop (𝓝 (σ.real univ)) := by
  rw [show σ.real univ = ∫ _ : ℝ, (1 : ℝ) ∂σ by
    rw [integral_const, smul_eq_mul, mul_one]]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun κ => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    filter_upwards [ae_nonneg hσ] with u hu
    obtain ⟨hl, hh⟩ := screen_bounds hu hκ
    rwa [Real.norm_eq_abs, abs_of_nonneg hl]
  · exact integrable_const _
  · filter_upwards [ae_nonneg hσ] with u hu
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul u)) (by simp : 1 + u * 0 ≠ 0)
    simp only [mul_zero, add_zero, div_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    have hd := (add_pos_of_nonneg_of_pos hu hκ).ne'
    have hsum : 1 + u * κ⁻¹ ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hu (inv_nonneg.mpr hκ.le))).ne'
    change 1 / (1 + u * κ⁻¹) = κ / (u + κ)
    field_simp [hκ.ne', hd, hsum]
    ring

private theorem screen_euler_limit (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : σ (Iio 0) = 0)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => ∫ u, ((n / t) / (u + n / t)) ^ n ∂σ)
      atTop (𝓝 (∫ u, Real.exp (-u * t) ∂σ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun n => Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    filter_upwards [ae_nonneg hσ] with u hu
    have hn' : 0 < (n : ℝ) / t := div_pos (Nat.cast_pos.mpr hn) ht
    obtain ⟨hl, hh⟩ := screen_bounds hu hn'
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl _)]
    exact pow_le_one₀ hl hh
  · exact integrable_const _
  · filter_upwards [ae_nonneg hσ] with u hu
    have h := (Real.tendsto_one_add_div_pow_exp (u * t)).inv₀ (Real.exp_ne_zero _)
    rw [← Real.exp_neg, ← neg_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hd := (add_pos_of_nonneg_of_pos hu (div_pos hn' ht)).ne'
    have hsum : 1 + u * t / n ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg hu ht.le) hn'.le)).ne'
    rw [← inv_pow]
    congr 1
    field_simp [ht.ne', hn'.ne', hd, hsum]
    ring

end Spectral

open Spectral

/-- The spectral measure of the reversible semigroup and its normalized resolvent. -/
public theorem spectralMeasureResolvent : Phi44Eps.SpectralMeasure.partResolvent.Stmt := by
  intro X _ _ B U hB hU hP f
  let μ := gibbsMeasure U
  let : IsProbabilityMeasure μ := hP
  let R := Semigroup.resolventCLM B μ
  have hR : Semigroup.IsResolventFamily R := Semigroup.isResolventFamily_resolventCLM B
  have hp : (R 1).IsPositive := resolvent_nonneg B μ
  have hT := hp.isSelfAdjoint
  have hs := spectrum_subset hp (hR.norm_le 1 one_pos)
  let σ₀ := energyMeasure (compactMeasure hT hs f)
  let : IsFiniteMeasure σ₀ := inferInstanceAs
    (IsFiniteMeasure ((compactMeasure hT hs f).restrict positiveCoordinate |>.map energy))
  have hsupp : σ₀ (Iio 0) = 0 := energyMeasure_support _
  have hpow {κ : ℝ} (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :=
    integral_energy_power hR hT hs f hκ hn
  obtain ⟨hresponse, hEuler, _⟩ := (diffusionSemigroupProperties X B U hB hU μ rfl hP).2 f
  have hmass : σ₀.real univ = ‖f‖ ^ 2 := by
    have h₁ := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (hR.tendsto_resolvent f)
    rw [real_inner_self_eq_norm_sq] at h₁
    refine tendsto_nhds_unique_of_eventuallyEq (screen_mass_limit σ₀ hsupp) h₁ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with κ hκ
    simpa only [pow_one] using hpow hκ Nat.one_pos
  have hσ₀ : IsSpectralMeasure B μ f σ₀ := by
    refine ⟨inferInstance, hsupp, fun t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · simp only [diffusionSemigroup, ite_true, mul_zero, Real.exp_zero, integral_const, smul_eq_mul,
        mul_one, real_inner_self_eq_norm_sq, hmass]
    · have hlim := (tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) (hEuler t ht)
      refine tendsto_nhds_unique_of_eventuallyEq hlim (screen_euler_limit σ₀ hsupp ht) ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have hnt : 0 < (n : ℝ) / t := div_pos (Nat.cast_pos.mpr hn) ht
      rw [hpow hnt hn]
      congr 1
      exact (congrFun (FunLike.coe_pow_eq_iterate (R (n / t)) n) f).symm
  have huniq (σ : Measure ℝ) (hσ : IsSpectralMeasure B μ f σ) : σ = σ₀ :=
    laplace_measure_unique hσ hσ₀
  refine ⟨⟨σ₀, hσ₀, huniq⟩, fun σ hσ κ hκ => ?_⟩
  rw [huniq σ hσ]
  have h₁ : ⟪f, R κ f⟫_ℝ = ∫ u, κ / (u + κ) ∂σ₀ := by
    simpa only [pow_one] using (hpow hκ Nat.one_pos).symm
  have h₂ : ‖R κ f‖ ^ 2 = ∫ u, (κ / (u + κ)) ^ 2 ∂σ₀ := by
    rw [hpow hκ (by decide : 0 < (2 : ℕ)), sq (R κ), mul_apply_eq_comp]
    exact (real_inner_self_eq_norm_sq (R κ f)).symm.trans
      (Semigroup.inner_resolventCLM B hκ (R κ f) f).symm
  have hr : Integrable (fun u => κ / (u + κ)) σ₀ := by
    simpa only [pow_one] using screen_integrable σ₀ hsupp hκ 1
  have hr₂ := screen_integrable σ₀ hsupp hκ 2
  have hcomp : ∀ᵐ u ∂σ₀, u / (u + κ) = 1 - κ / (u + κ) := by
    filter_upwards [ae_nonneg hsupp] with u hu
    field_simp [(add_pos_of_nonneg_of_pos hu hκ).ne']
    ring
  change ⟪f, R κ f⟫_ℝ = _ ∧ ‖R κ f‖ ^ 2 = _ ∧ ‖f - R κ f‖ ^ 2 = _ ∧
    diffusionResponse B μ κ f = _
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [norm_sub_sq_real, h₁, h₂]
    have he : (fun u => (u / (u + κ)) ^ 2) =ᵐ[σ₀]
        fun u => 1 - 2 * (κ / (u + κ)) + (κ / (u + κ)) ^ 2 := by
      filter_upwards [hcomp] with u hu
      rw [hu]
      ring
    have hd : Integrable (fun u => 1 - 2 * (κ / (u + κ))) σ₀ :=
      (integrable_const 1).sub (hr.const_mul 2)
    rw [integral_congr_ae he, integral_add hd hr₂, integral_sub (integrable_const 1) (hr.const_mul 2),
      integral_const_mul, integral_const, smul_eq_mul, mul_one, hmass]
  · rw [hresponse κ hκ, inner_sub_right, real_inner_self_eq_norm_sq]
    change ‖f‖ ^ 2 - ⟪f, R κ f⟫_ℝ = _
    rw [h₁, integral_congr_ae hcomp, integral_sub (integrable_const 1) hr, integral_const,
      smul_eq_mul, mul_one, hmass]

end Phi44Eps.Proofs
