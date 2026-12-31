module

public import KPZ.Defs.ValueAlong
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-! # Masses for the removed path law

At each periodic initial height, the initial density is bounded by a finite
multiple of the free heat measure. This controls the mass even when the height
depends on all the noise. The initial density is that of Section 8.2.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.ConditionalSplitProof

open Measurability HeightHeat

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

public theorem start_density_integral {T : ℝ} (hT : 0 < T) (H : Height)
    (y : Plane) {f : Plane → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂maximiser T H y) =
      ENNReal.ofReal (Real.exp (-smoothedHeight T H y)) *
        ∫⁻ w, ENNReal.ofReal (heatKernel T (y - w)) * f w *
          ENNReal.ofReal (Real.exp (H w)) := by
  rw [maximiser, lintegral_withDensity_eq_lintegral_mul _ (by unfold heatKernel; fun_prop) hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  rw [Pi.mul_apply, sub_eq_add_neg (H w), Real.exp_add, ENNReal.ofReal_mul (kernel_pos hT _).le,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  ac_rfl

public theorem lintegral_start_mix (s u : ℝ) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (ω : Ω) (μ : Measure Plane) [SFinite μ] (y : Plane)
    (hν : ν ω = μ.prod (Measure.dirac y)) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ X, G X ∂(bridgeKernel s u ∘ₖ ν) ω) =
      ∫⁻ w, ∫⁻ X, G X ∂bridge s u w y ∂μ := by
  rw [Kernel.lintegral_comp _ _ _ hG, hν,
    lintegral_prod _ (hG.lintegral_kernel (κ := bridgeKernel s u)).aemeasurable]
  apply lintegral_congr
  intro w
  have hm : Measurable (fun z => ∫⁻ X, G X ∂(bridgeKernel s u) (w, z)) :=
    (hG.lintegral_kernel (κ := bridgeKernel s u)).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' _ hm, bridgeKernel_apply]

public theorem measurable_mass_removed (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hm : Measurable (Function.uncurry ξ)) {J : Set ℝ} (hJ : MeasurableSet J)
    (s u : ℝ) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν] :
    Measurable (mass η d v ξ J s u ν) := by
  rw [mass_eq_pathMass]
  exact measurable_pathMass η hd hv hl hm hJ s u _ measurable_const

public theorem mass_as_mixture (s u : ℝ) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    {J : Set ℝ} (hJ : J ⊆ Icc s u) (ω : Ω)
    (hW : Measurable fun X => ENNReal.ofReal (weight η d v ξ J X ω)) :
    mass η d v ξ J s u ν ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂(bridgeKernel s u ∘ₖ ν) ω := by
  rw [Kernel.lintegral_comp _ _ _ hW]
  simp only [mass, inter_eq_left.mpr hJ, bridgeKernel_apply]

public theorem ae_mass_removed {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsRegularWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) {s u : ℝ} (hsu : s < u) {J : Set ℝ} (hJ : MeasurableSet J)
    (hsub : J ⊆ Icc s u) (y : Plane) (H : Ω → Height)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hν : ∀ᵐ ω ∂P, ν ω = (maximiser (u - s) (H ω) y).prod (Measure.dirac y)) :
    ∀ᵐ ω ∂P, mass η d v ξ J s u ν ω ≠ 0 ∧ mass η d v ξ J s u ν ω ≠ ⊤ := by
  let μ₀ := maximiser (u - s) (0 : Height) y
  let ν₀ := Kernel.const Ω (μ₀.prod (Measure.dirac y))
  have hT := sub_pos.mpr hsu
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let : IsProbabilityMeasure μ₀ := maximiser_probability (h := ⇑(0 : Height)) (C := 0)
    hT (ContinuousMap.continuous _).measurable (fun _ => le_rfl) y
  have hmean := (massMeanOne η d v l hd hv hdl Ω P ξ hξ.toIsWhiteNoise
    J hJ s u hsu (μ₀.prod (Measure.dirac y)) inferInstance)
  have hfin := ae_lt_top (measurable_mass_removed (η := η) hd hv hl
    hξ.measurable_uncurry hJ s u ν₀) (hmean.2.trans_ne ENNReal.one_ne_top)
  filter_upwards [hfin, hν, hper] with ω hω hνω hp
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ J X ω)
  have hW : Measurable W :=
    (measurable_weight_path η hd hv hl hξ.measurable_uncurry hJ
      ((Metric.isBounded_Icc s u).subset hsub) ω).ennreal_ofReal
  rw [mass_as_mixture s u ν hsub ω hW]
  constructor
  · rw [ne_eq, lintegral_eq_zero_iff hW]
    exact fun h => h.exists.elim fun X hX => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hX
  · obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := H ω) hp
    let B := ENNReal.ofReal (Real.exp (C - smoothedHeight (u - s) (H ω) y +
      smoothedHeight (u - s) (0 : Height) y))
    have hbound : maximiser (u - s) (H ω) y ≤ B • μ₀ := by
      unfold maximiser
      change volume.withDensity _ ≤ B • volume.withDensity _
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      apply withDensity_mono
      filter_upwards with w
      dsimp only [Pi.smul_apply, smul_eq_mul, B]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (kernel_pos hT _).le
      apply Real.exp_le_exp.mpr
      have hw := (le_abs_self (H ω w)).trans (hC w)
      change H ω w - smoothedHeight (u - s) (H ω) y ≤
        C - smoothedHeight (u - s) (H ω) y + smoothedHeight (u - s) (0 : Height) y +
          (0 - smoothedHeight (u - s) (0 : Height) y)
      linarith
    let : IsProbabilityMeasure (maximiser (u - s) (H ω) y) :=
      maximiser_probability (h := ⇑(H ω)) hT (H ω).continuous.measurable
        (fun w => (le_abs_self _).trans (hC w)) y
    rw [lintegral_start_mix s u ν ω _ y hνω hW]
    apply ne_top_of_le_ne_top (b := B * mass η d v ξ J s u ν₀ ω)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne)
    rw [mass_as_mixture s u ν₀ hsub ω hW,
      lintegral_start_mix s u ν₀ ω μ₀ y rfl hW]
    rw [← smul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' hbound le_rfl

end KPZ.Foundations.ConditionalSplitProof
