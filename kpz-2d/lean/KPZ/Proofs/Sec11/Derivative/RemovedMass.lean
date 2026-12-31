module

public import KPZ.Proofs.Sec11.Derivative.StartMass
import KPZ.Proofs.Sec11.Derivative.Heat
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.ConditionalSplit.Bridge
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Flow.Mass.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Split
import KPZ.Proofs.Foundations.Split.Gluing
import KPZ.Proofs.Common.Bridge

/-! # The initial heat segment after a removal

The bridge split at the first observation time gives the bivariate density used
here, and the integral with a smoothed start.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.DerivativeProof

open Foundations

variable {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
variable {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}

/-- The bivariate initial-edge distribution when the active set lies after the cut. -/
public theorem initialMass_removed_bivariate
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) {s r u : ℝ} (hsr : s < r) (hru : r < u)
    (hsub : I ⊆ Icc r u) (y : Plane) (H : Ω → Height)
    (G : Plane × Plane → ℝ≥0∞) (hG : Measurable G) (ω : Ω) :
    initialMass η d v ξ I s u y H (fun X => G (X s, X r)) ω =
      ∫⁻ x, (∫⁻ z, ENNReal.ofReal (heatKernel (r - s) (z - x)) *
        transitionKernel η d v ξ I r u z y ω * G (x, z)) *
        ENNReal.ofReal (Real.exp (H ω x)) := by
  have hsub' := hsub.trans (Icc_subset_Icc_left hsr.le)
  unfold initialMass
  simp only [inter_eq_left.mpr hsub']
  refine lintegral_congr fun x => ?_
  congr 1
  let W (X : Path) := ENNReal.ofReal (weight η d v ξ I X ω)
  have hW : Measurable W := (Measurability.measurable_weight_path η hd hv hl hξ hI
    ((Metric.isBounded_Icc r u).subset hsub) ω).ennreal_ofReal
  let F (X : Path) := G (x, X r) * W X
  have hF : Measurable F :=
    ((hG.comp measurable_prodMk_left).comp (ContinuousMap.measurable_eval r)).mul hW
  have hclamp (X : Path) : F (Path.clamp r u X) = F X := by
    have hr : Path.clamp r u X r = X r := by
      change X (max r (min u r)) = X r
      rw [min_eq_right hru.le, max_self]
    have hWclamp : W (Path.clamp r u X) = W X :=
      congrArg ENNReal.ofReal (Additivity.weight_clamp η (ξ := ξ) hsub X ω)
    change G (x, Path.clamp r u X r) * W (Path.clamp r u X) = _
    rw [hr, hWclamp]
  have hFstart (z : Plane) : (∫⁻ X, F X ∂bridge r u z y) =
      G (x, z) * ∫⁻ X, W X ∂bridge r u z y := by
    rw [← lintegral_const_mul _ hW]
    exact lintegral_congr_ae ((KPZ.bridge_ae_left r u z y).mono fun X hX => by
      change G (x, X r) * W X = _
      rw [hX])
  have hs := bridgeSplit s r u hsr hru x y (fun _ => 1) F measurable_const hF
  simp only [hclamp, one_mul, lintegral_const, measure_univ, mul_one, hFstart] at hs
  have hstart : (∫⁻ X, G (X s, X r) * W X ∂bridge s u x y) =
      ∫⁻ X, F X ∂bridge s u x y :=
    lintegral_congr_ae ((KPZ.bridge_ae_left s u x y).mono fun X hX => by
      change G (X s, X r) * W X = G (x, X r) * W X
      rw [hX])
  rw [hstart, hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  let k := heatKernel (u - s) (y - x)
  let a := heatKernel (r - s) (z - x)
  let b := heatKernel (u - r) (y - z)
  have hk := HeightHeat.kernel_pos (sub_pos.mpr (hsr.trans hru)) (y - x)
  have ha := HeightHeat.kernel_pos (sub_pos.mpr hsr) (z - x)
  have hc : ENNReal.ofReal k * ENNReal.ofReal (a * b / k) =
      ENNReal.ofReal a * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul ha.le]
    congr 1
    change k * (a * b / k) = a * b
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne']
  rw [← mul_assoc, hc, transitionKernel, inter_eq_left.mpr hsub]
  change _ = ENNReal.ofReal a * (ENNReal.ofReal b *
    (∫⁻ X, W X ∂bridge r u z y)) * G (x, z)
  ac_rfl

/-- A factor at the end of the free segment reads the heat-smoothed starting height. -/
public theorem initialMass_removed_smoothed
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) {s r u : ℝ} (hsr : s < r) (hru : r < u)
    (hsub : I ⊆ Icc r u) (y : Plane) (H : Ω → Height) (ω : Ω)
    {C : ℝ} (hH : ∀ x, H ω x ≤ C) (g : Plane → ℝ≥0∞) (hg : Measurable g) :
    initialMass η d v ξ I s u y H (fun X => g (X r)) ω =
      ∫⁻ z, g z * transitionKernel η d v ξ I r u z y ω *
        ENNReal.ofReal (Real.exp (smoothedHeight (r - s) (H ω) z)) := by
  have hrep := initialMass_removed_bivariate (η := η) hd hv hl hξ hI hsr hru hsub y H
    (g ∘ Prod.snd) (hg.comp measurable_snd) ω
  simp only [Function.comp_apply] at hrep
  rw [hrep]
  let A (x z : Plane) := ENNReal.ofReal (heatKernel (r - s) (z - x) * Real.exp (H ω x))
  have hA : Measurable (Function.uncurry A) := by
    unfold A Function.uncurry heatKernel
    fun_prop
  let T (z : Plane) := ((z, y), ω)
  let K (q : (Plane × Plane) × Ω) := transitionKernel η d v ξ I r u q.1.1 q.1.2 q.2
  have hT : Measurable T := (measurable_id.prodMk measurable_const).prodMk measurable_const
  have hK : Measurable K :=
    ConditionalSplitProof.measurable_transition (η := η) hd hv hl hξ r u hI
  let B : Plane → ℝ≥0∞ := g * (K ∘ T)
  have hB : Measurable B := hg.mul (hK.comp hT)
  have hswap : Measurable (fun p : Plane × Plane => A p.1 p.2 * B p.2) :=
    hA.mul (hB.comp measurable_snd)
  simp_rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ x, ∫⁻ z, A x z * B z := by
      refine lintegral_congr fun x => lintegral_congr fun z => ?_
      dsimp only [A, B, K, T, Pi.mul_apply, Function.comp_apply]
      rw [ENNReal.ofReal_mul (HeightHeat.kernel_pos (sub_pos.mpr hsr) _).le]
      ac_rfl
    _ = ∫⁻ z, B z * (∫⁻ x, A x z) := by
      rw [lintegral_lintegral_swap hswap.aemeasurable]
      refine lintegral_congr fun z => ?_
      have hAz := Measurable.of_uncurry_right (f := A) (y := z) hA
      rw [lintegral_mul_const _ hAz, mul_comm]
    _ = _ := by
      refine lintegral_congr fun z => congrArg (B z * ·) ?_
      unfold A smoothedHeight
      rw [Real.exp_log (HeightHeat.average_pos (sub_pos.mpr hsr) (H ω).continuous.measurable hH z),
        ofReal_integral_eq_lintegral_ofReal
          (HeightHeat.average_integrable (sub_pos.mpr hsr) (H ω).continuous.measurable hH z)
          (ae_of_all _ fun x => mul_nonneg (HeightHeat.kernel_pos (sub_pos.mpr hsr) _).le
            (Real.exp_pos (H ω x)).le)]

/-- A displacement larger than a prescribed radius during the free first unit is
exponentially suppressed, at the price of an extra unit of free heat time. -/
public theorem initialMass_removed_jump_bound
    (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l) (hξ : Measurable (Function.uncurry ξ))
    {I : Set ℝ} (hI : MeasurableSet I) {s u : ℝ} (hsu : s + 1 < u)
    (hsub : I ⊆ Icc (s + 1) u) (y : Plane) (H : Ω → Height)
    (ω : Ω) {R : ℝ} (hR : 0 ≤ R) :
    initialMass η d v ξ I s u y H ({X | R < ‖X (s + 1) - X s‖}.indicator 1) ω ≤
      ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4)) *
        initialMass η d v ξ I (s - 1) u y H 1 ω := by
  let G : Plane × Plane → ℝ≥0∞ := {p | R < ‖p.2 - p.1‖}.indicator 1
  have hG : Measurable G := measurable_one.indicator
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
  have h₁ : s < s + 1 := by linarith
  have h₂ : s - 1 < s + 1 := by linarith
  have ha := initialMass_removed_bivariate (η := η) hd hv hl hξ hI h₁ hsu hsub y H G hG ω
  have hb := initialMass_removed_bivariate (η := η) hd hv hl hξ hI h₂ hsu hsub y H
    (fun _ => 1) measurable_const ω
  have hEq : (fun X : Path => G (X s, X (s + 1))) =
      {X : Path | R < ‖X (s + 1) - X s‖}.indicator 1 := by
    funext X
    by_cases h : R < ‖X (s + 1) - X s‖ <;> simp [G, h]
  rw [hEq, add_sub_cancel_left] at ha
  change initialMass η d v ξ I (s - 1) u y H 1 ω = _ at hb
  rw [show s + 1 - (s - 1) = 2 by ring] at hb
  simp only [mul_one] at hb
  rw [ha, hb]
  let c := ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← mul_assoc, ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_of_nonneg_right (lintegral_mono fun z => ?_) (show (0 : ℝ≥0∞) ≤ _ from bot_le)
  change ENNReal.ofReal (heatKernel 1 (z - x)) * _ * G (x, z) ≤ c * (_ * _)
  by_cases hz : R < ‖z - x‖
  · have hg : G (x, z) = 1 := by simp [G, hz]
    rw [hg, mul_one, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (show (0 : ℝ≥0∞) ≤ _ from bot_le)
    change ENNReal.ofReal (heatKernel 1 (z - x)) ≤
      ENNReal.ofReal (2 * Real.exp (-(R ^ 2) / 4)) * ENNReal.ofReal (heatKernel 2 (z - x))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (heat_one_le_two hR hz.le)
  · have hg : G (x, z) = 0 := by simp [G, hz]
    rw [hg, mul_zero]
    exact bot_le

end KPZ.DerivativeProof
