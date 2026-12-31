module

public import KPZ.Statements.SHF.Setting
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Mass
public import KPZ.Proofs.SHF.Junction.MultiMoment

/-!
# The kernels of the mollified equation: mean and a uniform third moment

For a white noise of the plane, `s < t` and measurable `F ≥ 0`:

* `lintegral_kernelFlow_eq`: `∫ F d𝒵_{s,t} = ∫ Π_{s,t}(x,y) F(x,y) dx dy` at every sample point,
  and `measurable_lintegral_kernelFlow'`: it is measurable in the sample point;
* `mean_lintegral_kernelFlow`: `E[∫ F d𝒵_{s,t}] = ∬ F(x,y) p_{t-s}(y-x) dx dy`
  (`02-setting.tex:15`: "Each weight has mean one"; `Foundations.massMeanOne` and Tonelli; the
  same argument as in `KernelLimit/TestsMean.lean`, copied here);
* `cube_lintegral_kernelFlow_le`: for the reference cutoff `ε = e^{-2π/v}`, `0 < v ≤ 1`,
  `E[(∫ A(x)B(y) 𝒵_{s,t}(dx,dy))³] ≤ e^{C(t-s)} (‖A‖₂² ‖B‖₂²)^{3/2}` with `C` depending only on
  `η` (`KPZ.SHF.multi_mass_cube`, the third moment of `03-junction.tex:239-243`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.LimitProps

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The kernel `Π^{[s,t]}_{s,t}` is jointly measurable in the ends and the sample point. -/
theorem measurable_transitionKernel' (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) :
    Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Icc s t)
    measurableSet_Icc).2.1

/-- `∫ F d𝒵_{s,t} = ∫ Π_{s,t}(x,y) F(x,y) dx dy` at every sample point. -/
public theorem lintegral_kernelFlow_eq (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) (ω : Ω) :
    ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) =
      ∫⁻ z, transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω * F z := by
  have hm := (measurable_transitionKernel' η hξ hd hv hst).comp
    (measurable_id.prodMk (measurable_const (a := ω)))
  exact lintegral_withDensity_eq_lintegral_mul _ hm hF

/-- `ω ↦ ∫ F d𝒵_{s,t}(ω)` is measurable. -/
public theorem measurable_lintegral_kernelFlow' (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s t : ℝ} (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun ω => ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω)) := by
  simp_rw [lintegral_kernelFlow_eq η hξ hd hv hst hF]
  exact Measurable.lintegral_prod_right'
    (((measurable_transitionKernel' η hξ hd hv hst).comp
      (measurable_snd.prodMk measurable_fst)).mul (hF.comp measurable_snd))

/-- The mean of the kernel: `E[Π^{[s,t]}_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
theorem lintegral_transitionKernel' (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) (x y : Plane) :
    ∫⁻ ω, transitionKernel η d v ξ (Icc s t) s t x y ω ∂P =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) := by
  have hmass := Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc s t)
    measurableSet_Icc s t hst (Measure.dirac (x, y)) inferInstance
  have hmeas := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2
    (Icc s t) measurableSet_Icc).2.2 (Measure.dirac (x, y)) inferInstance
  have he : ∀ ω, transitionKernel η d v ξ (Icc s t) s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        mass η d v ξ (Icc s t) s t (Kernel.const Ω (Measure.dirac (x, y))) ω := by
    intro ω
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one]

/-- Tonelli for a jointly measurable kernel `K(z, ω)`. -/
theorem lintegral_swap_mul {P : Measure Ω} [IsProbabilityMeasure P] {K : Plane × Plane → Ω → ℝ≥0∞}
    (hK : Measurable (fun p : (Plane × Plane) × Ω => K p.1 p.2)) {F : Plane × Plane → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, (∫⁻ z, K z ω * F z) ∂P = ∫⁻ z, (∫⁻ ω, K z ω ∂P) * F z := by
  have h1 : Measurable fun q : Ω × (Plane × Plane) => K q.2 q.1 :=
    hK.comp (measurable_snd.prodMk measurable_fst)
  have hF' : Measurable (Function.uncurry fun ω (z : Plane × Plane) => K z ω * F z) :=
    h1.mul (hF.comp measurable_snd)
  rw [lintegral_lintegral_swap hF'.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact lintegral_mul_const _ (hK.comp ((measurable_const (a := z)).prodMk measurable_id))

/-- **The mean of the kernels**: `E[∫ F d𝒵_{s,t}] = ∬ F(x,y) p_{t-s}(y-x) dx dy`. -/
public theorem mean_lintegral_kernelFlow (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) {F : Plane × Plane → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, ∫⁻ z, F z ∂(kernelFlow η d v ξ s t ω) ∂P =
      ∫⁻ z, F z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  simp_rw [lintegral_kernelFlow_eq η hξ hd hv hst hF]
  rw [lintegral_swap_mul (K := fun z ω => transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω)
    (measurable_transitionKernel' η hξ hd hv hst) hF]
  refine lintegral_congr fun z => ?_
  rw [lintegral_transitionKernel' η hξ hd hv hst, mul_comm]

/-- The reference cutoff lies in the window `𝔉(1)` for `0 < v ≤ 1`. -/
theorem window_refCutoff {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) : Window 1 (refCutoff v) v where
  d_pos := Real.exp_pos _
  v_pos := hv
  v_le := hv1
  log_le := by
    have hπ : 0 < Real.pi := Real.pi_pos
    rw [refCutoff, one_div, ← Real.exp_neg, Real.log_exp, neg_neg]
    have : (2 * Real.pi)⁻¹ * (2 * Real.pi / v) = 1 / v := by
      field_simp
    linarith

/-- **A uniform third moment** of the kernels with the reference cutoff, tested against
`A(x) B(y)`. -/
public theorem cube_lintegral_kernelFlow_le : ∃ C : ℝ, 0 < C ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ (s t : ℝ), s < t → ∀ (A B : Plane → ℝ≥0∞), Measurable A → Measurable B →
      multiEnds A B (t - s) univ ≠ ⊤ →
      ∫⁻ ω, (∫⁻ z, A z.1 * B z.2 ∂(kernelFlow η (refCutoff v) v ξ s t ω)) ^ 3 ∂P ≤
        ENNReal.ofReal (Real.exp (C * (t - s))) *
          ((∫⁻ x, A x ^ 2) * ∫⁻ y, B y ^ 2) ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, hcube⟩ := multi_mass_cube η 1 le_rfl
  refine ⟨C, hC, fun v hv hv1 Ω _ P _ ξ hξ s t hst A B hA hB hfin => ?_⟩
  have hw := window_refCutoff hv hv1
  have hd : 0 < refCutoff v := Real.exp_pos _
  have key := hcube (refCutoff v) v hw ⊤ le_top le_top Ω P ξ hξ (Icc s t) measurableSet_Icc s t
    hst A B hA hB hfin
  refine le_of_eq_of_le ?_ key
  refine lintegral_congr fun ω => ?_
  congr 1
  have hAB : Measurable fun z : Plane × Plane => A z.1 * B z.2 :=
    (hA.comp measurable_fst).mul (hB.comp measurable_snd)
  have hdens : Measurable fun z : Plane × Plane =>
      A z.1 * B z.2 * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
    refine hAB.mul (ENNReal.measurable_ofReal.comp ?_)
    unfold heatKernel
    fun_prop
  have hM : Measurable fun z : Plane × Plane =>
      ∫⁻ X, ENNReal.ofReal (weight η (refCutoff v) v ξ (Icc s t ∩ Icc s t) X ω)
        ∂bridge s t z.1 z.2 := by
    have := Foundations.Measurability.measurable_inner η hd hv.le (l := ⊤)
      (by simp) hξ.measurable_uncurry (I := Icc s t) measurableSet_Icc s t
      (G := fun _ => 1) measurable_const
    simp only [one_mul] at this
    exact this.comp (measurable_id.prodMk (measurable_const (a := ω)))
  rw [lintegral_kernelFlow_eq η hξ.toIsWhiteNoise hd hv.le hst hAB, multiEnds,
    lintegral_withDensity_eq_lintegral_mul _ hdens hM]
  refine lintegral_congr fun z => ?_
  simp only [transitionKernel, Pi.mul_apply, inter_self]
  ring

end KPZ.SHF.LimitProps
