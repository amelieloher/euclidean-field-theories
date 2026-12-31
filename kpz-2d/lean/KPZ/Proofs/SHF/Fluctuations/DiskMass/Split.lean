module

public import KPZ.Defs.Products
public import KPZ.Defs.Noise
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Common.GaussianKernels

/-!
# Splitting the kernels at a time where the noise is off (SHF paper, Lemma 6.2)

Source: `paper-shf/sections/06-fluctuations.tex:107` ("since `∫ p_{T-1}(x) p_1(x'-x) dx = p_T(x')` and
`∫ p_1(y-y') dy = 1`") and `06:124` ("composition at the times `1/2` and `T`").

If the active set `I` lies in `[s, r]` (resp. `[r, t]`), the kernel `Π^I_{s,t}` is the kernel
`Π^I_{s,r}` followed by the heat kernel (resp. preceded by it), at every sample point
(`transitionKernel_split_right`, `transitionKernel_split_left`). The argument is the private
`split_cleared` of `KPZ.Proofs.SHF.KernelLimit.FunctionsForms` (copied): `Foundations.bridgeSplit`
with the weight on one side and `1` on the other, and `Additivity.weight_clamp`.
-/

public section

open MeasureTheory Set KPZ.Foundations.Measurability
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

variable (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω]

/-- The bridge split with heat-kernel weights (copy of `split_cleared`). -/
theorem split_cleared {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane)
    {G H : Path → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        (∫⁻ X, G (Path.clamp s r X) * H (Path.clamp r t X) ∂bridge s t x y) =
      ∫⁻ z, (ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        ENNReal.ofReal (heatKernel (t - r) (y - z))) *
        ((∫⁻ X, G X ∂bridge s r x z) * ∫⁻ X, H X ∂bridge r t z y) := by
  rw [Foundations.bridgeSplit s r t hsr hrt x y G H hG hH, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have h := Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
  rw [← mul_assoc, ← ENNReal.ofReal_mul h.le, mul_comm (heatKernel (t - s) (y - x)),
    div_mul_cancel₀ _ h.ne', ENNReal.ofReal_mul (Foundations.HeightHeat.kernel_pos
      (sub_pos.mpr hsr) (z - x)).le]

/-- The weight of `I` as a measurable function of the path. -/
theorem measurable_weight_ofReal {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I)
    (hb : Bornology.IsBounded I) (ω : Ω) :
    Measurable fun X : Path => ENNReal.ofReal (weight η d v ξ I X ω) :=
  ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv hl hξ hI hb ω)

/-- **The noise is off after `r`**: for `I ⊆ [s, r]` and `s < r < t`,
`Π^I_{s,t}(x,y) = ∫ Π^I_{s,r}(x,z) p_{t-r}(y-z) dz`, at every sample point. -/
theorem transitionKernel_split_right {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) (hIsub : I ⊆ Icc s r) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω =
      ∫⁻ z, transitionKernel η d v ξ I s r x z ω *
        ENNReal.ofReal (heatKernel (t - r) (y - z)) := by
  have hb : Bornology.IsBounded I := (Metric.isBounded_Icc s r).subset hIsub
  have h₁ : I ∩ Icc s t = I := inter_eq_left.2 (hIsub.trans (Icc_subset_Icc le_rfl hrt.le))
  have h₂ : I ∩ Icc s r = I := inter_eq_left.2 hIsub
  set W : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ I X ω)
  have hW : Measurable W := measurable_weight_ofReal η hd hv hl hξ hI hb ω
  have hcl : ∀ X, W (Path.clamp s r X) = W X := fun X => congrArg ENNReal.ofReal
    (Foundations.Additivity.weight_clamp η hIsub X ω)
  have key := split_cleared hsr hrt x y hW (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [hcl, mul_one, lintegral_one, measure_univ] at key
  unfold transitionKernel
  rw [h₁, h₂]
  change ENNReal.ofReal (heatKernel (t - s) (y - x)) * ∫⁻ X, W X ∂bridge s t x y = _
  rw [key]
  refine lintegral_congr fun z => ?_
  change _ = ENNReal.ofReal (heatKernel (r - s) (z - x)) * (∫⁻ X, W X ∂bridge s r x z) * _
  ring

/-- **The noise is off before `r`**: for `I ⊆ [r, t]` and `s < r < t`,
`Π^I_{s,t}(x,y) = ∫ p_{r-s}(z-x) Π^I_{r,t}(z,y) dz`, at every sample point. -/
theorem transitionKernel_split_left {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ} (hI : MeasurableSet I)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) (hIsub : I ⊆ Icc r t) (x y : Plane) (ω : Ω) :
    transitionKernel η d v ξ I s t x y ω =
      ∫⁻ z, ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        transitionKernel η d v ξ I r t z y ω := by
  have hb : Bornology.IsBounded I := (Metric.isBounded_Icc r t).subset hIsub
  have h₁ : I ∩ Icc s t = I := inter_eq_left.2 (hIsub.trans (Icc_subset_Icc hsr.le le_rfl))
  have h₂ : I ∩ Icc r t = I := inter_eq_left.2 hIsub
  set W : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ I X ω)
  have hW : Measurable W := measurable_weight_ofReal η hd hv hl hξ hI hb ω
  have hcl : ∀ X, W (Path.clamp r t X) = W X := fun X => congrArg ENNReal.ofReal
    (Foundations.Additivity.weight_clamp η hIsub X ω)
  have key := split_cleared hsr hrt x y (measurable_const (a := (1 : ℝ≥0∞))) hW
  simp only [hcl, one_mul, lintegral_one, measure_univ] at key
  unfold transitionKernel
  rw [h₁, h₂]
  change ENNReal.ofReal (heatKernel (t - s) (y - x)) * ∫⁻ X, W X ∂bridge s t x y = _
  rw [key]
  refine lintegral_congr fun z => ?_
  change _ = _ * (ENNReal.ofReal (heatKernel (t - r) (y - z)) * ∫⁻ X, W X ∂bridge r t z y)
  ring

/-- `Π^I_{s,t}(x,·)` integrated over the end, when the noise is off after `r`:
`∫ Π^I_{s,t}(x,y) dy = ∫ Π^I_{s,r}(x,z) dz`. -/
theorem lintegral_transitionKernel_split_right {ξ : NoiseSpace l → Ω → ℝ} (hd : 0 < d)
    (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ)) {I : Set ℝ}
    (hI : MeasurableSet I) {s r t : ℝ} (hsr : s < r) (hrt : r < t) (hIsub : I ⊆ Icc s r)
    (x : Plane) (ω : Ω) (hm : Measurable fun z => transitionKernel η d v ξ I s r x z ω) :
    ∫⁻ y, transitionKernel η d v ξ I s t x y ω =
      ∫⁻ z, transitionKernel η d v ξ I s r x z ω := by
  simp_rw [transitionKernel_split_right η hd hv hl hξ hI hsr hrt hIsub x _ ω]
  have hj : Measurable (Function.uncurry fun (y z : Plane) =>
      transitionKernel η d v ξ I s r x z ω * ENNReal.ofReal (heatKernel (t - r) (y - z))) :=
    (hm.comp measurable_snd).mul
      ((measurable_ofReal_heatKernel (t - r)).comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hj.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hmz : Measurable fun y : Plane => ENNReal.ofReal (heatKernel (t - r) (y - z)) :=
    (measurable_ofReal_heatKernel (t - r)).comp (measurable_id.sub_const z)
  rw [lintegral_const_mul _ hmz, lintegral_heatKernel_sub_right (sub_pos.2 hrt), mul_one]

end KPZ.SHF.DiskMassProof

end
