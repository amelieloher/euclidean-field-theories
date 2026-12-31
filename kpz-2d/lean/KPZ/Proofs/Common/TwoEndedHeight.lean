module

public import KPZ.Defs.Growth
public import KPZ.Defs.Sec09a.Setting
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded

/-! Measurability and variance of two-ended heights. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

public theorem twoEndedHeight_variance_origin (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (x y : Plane) :
    variance (twoEndedHeight η d v ξ s t x y) P =
      variance (twoEndedHeight η d v ξ 0 (t - s) 0 0) P := by
  let T := t - s
  have hT : 2 ≤ T := by dsimp only [T]; linarith
  have hT₀ : 0 < T := by linarith
  let a := T⁻¹ • (y - x)
  have he : T • a = y - x := by
    unfold a
    rw [smul_smul, mul_inv_cancel₀ hT₀.ne', one_smul]
  have h := (Foundations.twoEndedInvariance η d v l hd hv hdl Ω P ξ hξ x a s 1
    (fun _ => 0) (fun _ => T) (fun _ => 0) (fun _ => 0)
    (fun _ => by simpa only [zero_add] using hT)).1
  have ht : T + s = t := by unfold T; ring
  have hlaw : P.map (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ s t x y ω) =
      P.map (fun ω (_ : Fin 1) => twoEndedHeight η d v ξ 0 T 0 0 ω) := by
    simpa only [ht, zero_add, zero_smul, add_zero, he, add_sub_cancel] using h
  have hm₀ := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).2.1 x y
  have hm₁ := (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ 0 T (by simpa using hT)).2.1 0
    0
  have hvar (G : Ω → ℝ) (hG : Measurable G) : variance G P =
      variance (fun u : Fin 1 → ℝ => u 0) (P.map (fun ω (_ : Fin 1) => G ω)) := by
    rw [variance_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
      (Measurable.of_eval fun _ => hG).aemeasurable]
    rfl
  change _ = variance (twoEndedHeight η d v ξ 0 T 0 0) P
  rw [hvar _ hm₀, hvar _ hm₁, hlaw]

public theorem measurable_twoEndedHeight_endpoints {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (η : Mollifier) {d v : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (s t : ℝ) (hst : s + 2 ≤ t) :
    Measurable (fun p : (Plane × Plane) × Ω => twoEndedHeight η d v ξ s t p.1.1 p.1.2 p.2) := by
  have h := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst
  exact measurable_uncurry_of_continuous_of_measurable h.2.2.2 (fun xy => h.2.1 xy.1 xy.2)

public theorem twoEndedGrowthSize_eq_lpNorm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (s : ℝ)
    (hF : AEMeasurable (twoEndedHeight η d v ξ 0 s 0 0) P) :
    twoEndedGrowthSize η d v P ξ s =
      1 + lpNorm (fun ω => twoEndedHeight η d v ξ 0 s 0 0 ω - meanHeight η d v P ξ s) 2 P := by
  let F := twoEndedHeight η d v ξ 0 s 0 0
  have hm : AEStronglyMeasurable (fun ω => F ω - ∫ ω', F ω' ∂P) P :=
    hF.aestronglyMeasurable.sub aestronglyMeasurable_const
  unfold twoEndedGrowthSize meanHeight
  rw [variance_eq_integral hF, Real.sqrt_eq_rpow,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div, F]

end KPZ
