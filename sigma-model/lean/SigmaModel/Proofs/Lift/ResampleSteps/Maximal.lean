module

public import SigmaModel.Proofs.Lift.ResampleSteps.Common
public import SigmaModel.Proofs.Lift.ResampleSteps.NoiseVariation

/-! The maximal resampling step, l.lift.resample, L3836–L3842. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SigmaModel
namespace LiftResampleSteps

private theorem diagonalMaximal {Q X : Type*} [MeasurableSpace Q] [MeasurableSpace X]
    [MeasurableEq X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : Q × X → ℝ≥0∞) (hf : Measurable f) (hf₁ : ∀ q, ∫⁻ x, f (q, x) ∂μ = 1) :
    ∃ κ : Kernel (Q × Q) (X × X), IsMarkovKernel κ ∧ ∀ q q' : Q,
        Bg.IsCoupling (μ.withDensity fun x => f (q, x))
          (μ.withDensity fun x => f (q', x)) (κ (q, q')) ∧
        (q = q' → ∀ᵐ z ∂κ (q, q'), z.1 = z.2) ∧
        κ (q, q') {z | z.1 ≠ z.2} =
          (∫⁻ x, (f (q, x) - f (q', x)) + (f (q', x) - f (q, x)) ∂μ) / 2 := by
  let f₁ : (Q × Q) × X → ℝ≥0∞ := fun p => f (p.1.1, p.2)
  let f₂ : (Q × Q) × X → ℝ≥0∞ := fun p => f (p.1.2, p.2)
  have h₁ : Measurable f₁ := hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h₂ : Measurable f₂ := hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨κ, hκ, h⟩ := Bg.MaximalCoupling.proof (Q × Q) X μ f₁ f₂ h₁ h₂
    (fun p => hf₁ p.1) (fun p => hf₁ p.2)
  refine ⟨κ, hκ, fun q q' => ⟨(h (q, q')).1, ?_, (h (q, q')).2⟩⟩
  rintro rfl
  rw [ae_iff]
  simpa only [f₁, f₂, tsub_self, add_zero, lintegral_zero, ENNReal.zero_div] using (h (q, q)).2

theorem maximal_kernel {n : ℕ} {g : StepGrid} {A : ℕ → ℝ} (hn : 2 ≤ n)
    (hg : g.IsRegular A) {b : ℝ} (hb : 0 < b) :
    ∃ κ : Kernel (Config g.block n × Config g.block n) (Sph n × Sph n),
      IsMarkovKernel κ ∧ ∀ q q' : Config g.block n,
        Bg.IsCoupling (liftBlockLaw g b q) (liftBlockLaw g b q') (κ (q, q')) ∧
        (q = q' → ∀ᵐ z ∂κ (q, q'), z.1 = z.2) ∧
        κ (q, q') {z | z.1 ≠ z.2} =
          (∫⁻ v, (ENNReal.ofReal (density g b q v) - ENNReal.ofReal (density g b q' v)) +
            (ENNReal.ofReal (density g b q' v) - ENNReal.ofReal (density g b q v))
            ∂sphUnif n) / 2 := by
  let _ : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  let f : Config g.block n × Sph n → ℝ≥0∞ := fun p => ENNReal.ofReal (density g b p.1 p.2)
  have hm : Measurable f := (density_measurable g hn hg hb).ennreal_ofReal
  have he (q : Config g.block n) : liftBlockLaw g b q =
      (sphUnif n).withDensity (fun x => f (q, x)) := rfl
  simp only [he]
  exact diagonalMaximal (sphUnif n) f hm (density_mass g hn hg hb)

private theorem residual_density (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (ENNReal.ofReal a - ENNReal.ofReal c) + (ENNReal.ofReal c - ENNReal.ofReal a) =
      ENNReal.ofReal |a - c| := by
  rcases le_total a c with h | h
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), zero_add, ← ENNReal.ofReal_sub _ ha,
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  · rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal h), add_zero, ← ENNReal.ofReal_sub _ hc,
      abs_of_nonneg (sub_nonneg.mpr h)]

private theorem residual_integral {n : ℕ} (hn : 0 < n) (b : ℝ) (u v : Sph n) :
    (∫⁻ w, (ENNReal.ofReal (outputDensity b u w) - ENNReal.ofReal (outputDensity b v w)) +
      (ENNReal.ofReal (outputDensity b v w) - ENNReal.ofReal (outputDensity b u w))
      ∂sphUnif n) =
      ENNReal.ofReal (∫ w, |outputDensity b u w - outputDensity b v w| ∂sphUnif n) := by
  let _ := isProbabilityMeasure_sphUnif hn
  simp_rw [residual_density _ _ (Bg.SpherePolar.outputDensity_nonneg _ _ _)
    (Bg.SpherePolar.outputDensity_nonneg _ _ _)]
  symm
  apply ofReal_integral_eq_lintegral_ofReal
  · apply Continuous.integrable_of_hasCompactSupport
    · unfold outputDensity
      fun_prop
    · exact HasCompactSupport.of_compactSpace _
  · exact Filter.Eventually.of_forall fun _ => abs_nonneg _

end LiftResampleSteps

open LiftResampleSteps in
theorem LiftResampleMaximalStep.proof : LiftResampleMaximalStep.Stmt := by
  intro n hn A
  obtain ⟨K, hK, hvar⟩ := Bg.SpherePolar.noise_variation n (by omega)
  refine ⟨54 * max 1 (A 0) * K, by positivity, ?_⟩
  intro g b hg hb
  obtain ⟨κ, hκ, h⟩ := maximal_kernel (by omega : 2 ≤ n) hg (by linarith : 0 < b)
  refine ⟨κ, hκ, fun q q' => ⟨(h q q').1.1, (h q q').1.2, (h q q').2.1, ?_⟩⟩
  intro δ hδ hd hc hm hm'
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  rw [(h q q').2.2]
  simp_rw [pole_density g e b q hm, pole_density g e b q' hm']
  rw [residual_integral (by omega : 0 < n)]
  have hdens := hvar b hb (pole g e q) (pole g e q')
  have hdir := pole_sub_le g e q q' hm hm'
  have hmean := mean_sub_le g hg q q' hδ hd hc
  have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
  calc
    _ ≤ ENNReal.ofReal (∫ w, |outputDensity b (pole g e q) w -
        outputDensity b (pole g e q') w| ∂sphUnif n) := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right' (by norm_num)
    _ ≤ ENNReal.ofReal (K * Real.sqrt b * dist (pole g e q) (pole g e q')) :=
      ENNReal.ofReal_le_ofReal hdens
    _ ≤ ENNReal.ofReal (K * Real.sqrt b * (3 * (18 * max 1 (A 0) / g.side ^ 2 * δ))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (hdir.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))) (by positivity))
    _ = _ := by congr 1; ring

end SigmaModel


