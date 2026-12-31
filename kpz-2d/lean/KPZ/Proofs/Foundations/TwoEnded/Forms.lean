module

public import KPZ.Statements.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Covariance
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# The two free ends of the bridge mass

Split at the two ends of the active interval and clear the heat-kernel denominators.
Source: Section 8.2.
-/

namespace KPZ.Foundations

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

private theorem weight_clamp (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] (ξ : NoiseSpace l → Ω → ℝ)
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) {I : Set ℝ}
    (hI : MeasurableSet I) (hIf : volume I < ⊤) {a b : ℝ} (hsub : I ⊆ Icc a b)
    (X : Path) (ω : Ω) :
    weight η d v ξ I (Path.clamp a b X) ω = weight η d v ξ I X ω := by
  have he : pathProfile η d v l I (Path.clamp a b X) = pathProfile η d v l I X := by
    apply Lp.ext
    filter_upwards [Profile.ae_profile_eq η hd hv hl hI hIf (Path.clamp a b X),
      Profile.ae_profile_eq η hd hv hl hI hIf X] with p h₁ h₂
    rw [h₁, h₂]
    by_cases hp : p.1 ∈ I
    · have h := hsub hp
      simp only [pathProfileFun, Path.clamp]
      change _ * periodize l (rescale d η) (X (max a (min b p.1)) - p.2) = _
      rw [min_eq_right h.2, max_eq_right h.1]
    · simp [pathProfileFun, indicator_of_notMem hp]
  simp only [weight, he]

private theorem split_cleared {s r t : ℝ} (hsr : s < r) (hrt : r < t) (x y : Plane)
    {G H : Path → ℝ≥0∞} (hG : Measurable G) (hH : Measurable H) :
    ENNReal.ofReal (heatKernel (t - s) (y - x)) *
        (∫⁻ X, G (Path.clamp s r X) * H (Path.clamp r t X) ∂bridge s t x y) =
      ∫⁻ z, (ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        ENNReal.ofReal (heatKernel (t - r) (y - z))) *
        ((∫⁻ X, G X ∂bridge s r x z) * ∫⁻ X, H X ∂bridge r t z y) := by
  rw [bridgeSplit s r t hsr hrt x y G H hG hH, ← lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have h := KPZ.Foundations.HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hrt)) (y - x)
  rw [← mul_assoc, ← ENNReal.ofReal_mul h.le, mul_comm (heatKernel (t - s) (y - x)),
    div_mul_cancel₀ _ h.ne', ENNReal.ofReal_mul (KPZ.Foundations.HeightHeat.kernel_pos
      (sub_pos.mpr hsr) (z - x)).le]

/-- At each sample point, the middle kernel is convolved with two free heat kernels. -/
public theorem twoEndedForms : TwoEndedForms.Stmt := by
  intro η d v l hd hv hdl Ω _ P _ ξ hξ s t hst x y ω
  let a := s + 1
  let b := t - 1
  have hsa : s < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbt : b < t := by dsimp [b]; linarith
  have ha : a - s = 1 := by dsimp [a]; ring
  have hb : t - b = 1 := by dsimp [b]; ring
  let J := Icc a b
  let W : Path → ℝ≥0∞ := fun X => ENNReal.ofReal (weight η d v ξ J X ω)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Measurability.measurable_weight_path η hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
      hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc a b) ω)
  have hclamp {u w : ℝ} (hJ : J ⊆ Icc u w) (X : Path) :
      W (Path.clamp u w X) = W X := congrArg ENNReal.ofReal
    (weight_clamp η ξ hd hv ((ENNReal.ofReal_pos.2 hd).trans_le hdl)
      measurableSet_Icc (Metric.isBounded_Icc a b).measure_lt_top hJ X ω)
  have h₁ := split_cleared (hsa.trans hab) hbt x y hW (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [hclamp (Icc_subset_Icc_left hsa.le), mul_one, lintegral_one,
    measure_univ, hb] at h₁
  have h₂ (z : Plane) := split_cleared hsa hab x z
    (measurable_const (a := (1 : ℝ≥0∞))) hW
  simp only [hclamp (Subset.rfl : J ⊆ Icc a b), one_mul, lintegral_one,
    measure_univ, ha] at h₂
  have hJ : J ∩ Icc s t = J :=
    inter_eq_left.mpr (Icc_subset_Icc hsa.le hbt.le)
  unfold twoEndedMass mass transitionKernel
  rw [Kernel.const_apply, lintegral_dirac]
  change ENNReal.ofReal (heatKernel (t - s) (y - x)) *
      (∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ Icc s t) X ω) ∂bridge s t x y) =
    ∫⁻ u, ∫⁻ z, ENNReal.ofReal (heatKernel 1 (u - x)) *
      (ENNReal.ofReal (heatKernel (b - a) (z - u)) *
        (∫⁻ X, ENNReal.ofReal (weight η d v ξ (J ∩ J) X ω) ∂bridge a b u z)) *
      ENNReal.ofReal (heatKernel 1 (y - z))
  rw [hJ, inter_self]
  change _ * (∫⁻ X, W X ∂bridge s t x y) = _
  rw [h₁]
  let F (u z : Plane) := ENNReal.ofReal (heatKernel 1 (u - x)) *
    (ENNReal.ofReal (heatKernel (b - a) (z - u)) * (∫⁻ X, W X ∂bridge a b u z)) *
    ENNReal.ofReal (heatKernel 1 (y - z))
  change _ = ∫⁻ u, ∫⁻ z, F u z
  have hm : Measurable (Function.uncurry F) := by
    have hi := Measurability.measurable_lintegral_bridge a b
      (Ω := Ω) (f := fun p => W p.2) (hW.comp measurable_snd)
    exact (((KPZ.measurable_ofReal_heatKernel 1).comp (measurable_fst.sub_const x)).mul
      (((KPZ.measurable_ofReal_heatKernel (b - a)).comp (measurable_snd.sub measurable_fst)).mul
        (hi.comp (measurable_id.prodMk (measurable_const (a := ω)))))).mul
      ((KPZ.measurable_ofReal_heatKernel 1).comp (measurable_snd.const_sub y))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro z
  change _ = ∫⁻ u, (_ * _) * ENNReal.ofReal (heatKernel 1 (y - z))
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_right_comm, h₂ z]
  congr 1
  exact lintegral_congr fun u => mul_assoc _ _ _

end

end KPZ.Foundations
