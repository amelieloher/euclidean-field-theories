module

public import KPZ.Statements.SHF.KernelLimit
public import KPZ.Statements.Foundations.Products
import KPZ.Proofs.Foundations.Measurability

/-!
# The mean of the kernels of the mollified equation (SHF paper, Lemma 2.3(b))

Source: `paper-shf/sections/02-setting.tex:15` ("Each weight has mean one, so
`E[K^I_{s,t}(x,y)] = p_{t-s}(y-x)`"), used in the proof of Lemma 2.3(b) at `02-setting.tex:162`.

For a white noise of the plane and `s < t`:
* `kernelFlow_lintegral`: `∫ f d𝒵_{s,t} = ∫ Π_{s,t}(x,y) f(x,y) dx dy` at every sample point;
* `measurable_lintegral_kernelFlow`: `ω ↦ ∫ f d𝒵_{s,t}(ω)` is measurable;
* `lintegral_lintegral_kernelFlow`: `E[∫ f d𝒵_{s,t}] = ∬ f(x,y) p_{t-s}(y-x) dx dy`, from the mean
  one of the masses (`Foundations.MassMeanOne`) and Tonelli.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.SHF

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- The transition kernel `Π^{[s,t]}_{s,t}` is jointly measurable in the ends and the sample. -/
public theorem measurable_transitionKernel_Icc (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s t : ℝ} (hst : s < t) :
    Measurable (fun p : (Plane × Plane) × Ω =>
      transitionKernel η d v ξ (Set.Icc s t) s t p.1.1 p.1.2 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Set.Icc s t)
    measurableSet_Icc).2.1

/-- `∫ f d𝒵_{s,t} = ∫ Π_{s,t}(x,y) f(x,y) dx dy` at every sample point. -/
public theorem kernelFlow_lintegral (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {s t : ℝ} (hst : s < t) {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) (ω : Ω) :
    ∫⁻ z, f z ∂(kernelFlow η d v ξ s t ω) =
      ∫⁻ z, transitionKernel η d v ξ (Set.Icc s t) s t z.1 z.2 ω * f z := by
  have hm := (measurable_transitionKernel_Icc η hξ hd hv hst).comp
    (measurable_id.prodMk (measurable_const (a := ω)))
  exact lintegral_withDensity_eq_lintegral_mul _ hm hf

/-- `ω ↦ ∫ f d𝒵_{s,t}(ω)` is measurable. -/
public theorem measurable_lintegral_kernelFlow (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s t : ℝ} (hst : s < t) {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun ω => ∫⁻ z, f z ∂(kernelFlow η d v ξ s t ω)) := by
  simp_rw [kernelFlow_lintegral η hξ hd hv hst hf]
  have hm := measurable_transitionKernel_Icc η hξ hd hv hst
  exact Measurable.lintegral_prod_right'
    ((hm.comp (measurable_snd.prodMk measurable_fst)).mul (hf.comp measurable_snd))

/-- The mean of the kernel: `E[Π^{[s,t]}_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
public theorem lintegral_transitionKernel_Icc (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s t : ℝ} (hst : s < t) (x y : Plane) :
    ∫⁻ ω, transitionKernel η d v ξ (Set.Icc s t) s t x y ω ∂P =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) := by
  have hmass := Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Set.Icc s t)
    measurableSet_Icc s t hst (Measure.dirac (x, y)) inferInstance
  have hmeas := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2
    (Set.Icc s t) measurableSet_Icc).2.2 (Measure.dirac (x, y)) inferInstance
  have he : ∀ ω, transitionKernel η d v ξ (Set.Icc s t) s t x y ω =
      ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        mass η d v ξ (Set.Icc s t) s t (Kernel.const Ω (Measure.dirac (x, y))) ω := by
    intro ω
    simp only [transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one]

/-- Tonelli for a jointly measurable kernel `K(z, ω)`. -/
private theorem lintegral_swap_mul {K : Plane × Plane → Ω → ℝ≥0∞}
    (hK : Measurable (fun p : (Plane × Plane) × Ω => K p.1 p.2)) {f : Plane × Plane → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ z, K z ω * f z) ∂P = ∫⁻ z, (∫⁻ ω, K z ω ∂P) * f z := by
  have h1 : Measurable fun q : Ω × (Plane × Plane) => K q.2 q.1 :=
    hK.comp (measurable_snd.prodMk measurable_fst)
  have hF : Measurable (Function.uncurry fun ω (z : Plane × Plane) => K z ω * f z) :=
    h1.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun z => ?_
  exact lintegral_mul_const _ (hK.comp ((measurable_const (a := z)).prodMk measurable_id))

/-- **The mean of the kernels**: `E[∫ f d𝒵_{s,t}] = ∬ f(x,y) p_{t-s}(y-x) dx dy` for measurable
`f ≥ 0` (`02-setting.tex:15`). -/
public theorem lintegral_lintegral_kernelFlow (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {s t : ℝ} (hst : s < t) {f : Plane × Plane → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂(kernelFlow η d v ξ s t ω) ∂P =
      ∫⁻ z, f z * ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  simp_rw [kernelFlow_lintegral η hξ hd hv hst hf]
  rw [lintegral_swap_mul (K := fun z ω => transitionKernel η d v ξ (Set.Icc s t) s t z.1 z.2 ω)
    (measurable_transitionKernel_Icc η hξ hd hv hst) hf]
  refine lintegral_congr fun z => ?_
  rw [lintegral_transitionKernel_Icc η hξ hd hv hst, mul_comm]

end KPZ.SHF
