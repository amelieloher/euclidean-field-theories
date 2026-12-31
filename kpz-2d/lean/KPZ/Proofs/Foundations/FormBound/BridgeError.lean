module

public import KPZ.Proofs.Foundations.FormBound.SplitStep
import KPZ.Proofs.Foundations.FormBound.BridgeEval
import KPZ.Proofs.Foundations.FormBound.GaussianError
import KPZ.Proofs.Foundations.FeynmanKac.Drift
import KPZ.Proofs.Foundations.FeynmanKac.Pathwise
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Comparing a short bridge kernel to a midpoint step

The time integral differs from its midpoint value by the Lipschitz bound
on the affine part of the bridge and the standard bridge fluctuation.
The latter contribution is truncated at the bound on the potential, so
dominated convergence suffices to obtain a time-dependent coefficient
tending to zero. The Gaussian with doubled time absorbs the affine term.
-/

open Filter MeasureTheory KPZ KPZ.Foundations.FeynmanKac
open scoped ENNReal NNReal Topology unitInterval

namespace KPZ.Foundations.FormBound

private theorem bridgePath_displacement {n : ℕ} (x y : Fin n → Plane) (s r : ℝ)
    (b : Fin n → C(I, Plane)) :
    ‖(fun i => bridgePath 0 s (x i) (y i) (b i) r) -
        (fun i => bridgePath 0 s (x i) (y i) (b i) (s / 2))‖ ≤
      ‖y - x‖ + 2 * Real.sqrt s * ‖b‖ := by
  let θ (u : ℝ) : I := Set.projIcc 0 1 zero_le_one ((u - 0) / (s - 0))
  let a := (θ r : ℝ) - (θ (s / 2) : ℝ)
  let d (i : Fin n) := b i (θ r) - b i (θ (s / 2))
  have hd : ‖d‖ ≤ 2 * ‖b‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h₁ := ((b i).norm_coe_le_norm (θ r)).trans (norm_le_pi_norm b i)
    have h₂ := ((b i).norm_coe_le_norm (θ (s / 2))).trans (norm_le_pi_norm b i)
    exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
  have ha : |a| ≤ 1 := abs_le.mpr ⟨by
    dsimp only [a]
    linarith only [(θ r).2.1, (θ (s / 2)).2.2],
    by
      dsimp only [a]
      linarith only [(θ r).2.2, (θ (s / 2)).2.1]⟩
  have he : (fun i => bridgePath 0 s (x i) (y i) (b i) r) -
      (fun i => bridgePath 0 s (x i) (y i) (b i) (s / 2)) =
        a • (y - x) + Real.sqrt s • d := by
    funext i
    change x i + (θ r : ℝ) • (y i - x i) + Real.sqrt (s - 0) • b i (θ r) -
      (x i + (θ (s / 2) : ℝ) • (y i - x i) + Real.sqrt (s - 0) • b i (θ (s / 2))) =
      a • (y i - x i) + Real.sqrt s • d i
    dsimp only [d, a]
    rw [sub_zero, sub_smul, smul_sub (Real.sqrt s)]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s)]
  exact add_le_add (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right ha (norm_nonneg (y - x))) (by
      convert mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg s) using 1
      ring)

private noncomputable def bridgeRemainder (n : ℕ) (K : ℝ) (L : ℝ≥0) (s : ℝ) : ℝ :=
  ∫ b : Fin n → C(I, Plane), min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖)
    ∂Measure.pi (fun _ => stdBridge)

private theorem bridgeRemainder_nonneg (n : ℕ) {K : ℝ} (hK : 0 ≤ K) (L : ℝ≥0) (s : ℝ) :
    0 ≤ bridgeRemainder n K L s :=
  integral_nonneg fun _ => le_min hK (by positivity)

private theorem bridgeRemainder_tendsto (n : ℕ) {K : ℝ} (hK : 0 ≤ K) (L : ℝ≥0) :
    Tendsto (bridgeRemainder n K L) (𝓝 0) (𝓝 0) := by
  let ν : Measure (Fin n → C(I, Plane)) := Measure.pi fun _ => stdBridge
  have hν : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let F (s : ℝ) (b : Fin n → C(I, Plane)) := min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖)
  have he (b : Fin n → C(I, Plane)) : F 0 b = 0 := by simp [F, hK]
  have h : Tendsto (fun s => ∫ b, F s b ∂ν) (𝓝 0) (𝓝 (∫ b, F 0 b ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    · exact Eventually.of_forall fun s => (show Continuous (F s) by unfold F; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun s => ae_of_all _ fun b => by
        change |F s b| ≤ K
        rw [abs_of_nonneg (le_min hK (by positivity))]
        exact min_le_left _ _
    · exact integrable_const K
    · exact ae_of_all _ fun b => (show Continuous (fun s => F s b) by unfold F; fun_prop).tendsto 0
  change Tendsto (fun s => ∫ b, F s b ∂ν) (𝓝 0) (𝓝 0)
  simpa only [he, integral_zero] using h

private theorem bridge_exp_le {n : ℕ} {V : (Fin n → Plane) → ℝ} {L : ℝ≥0}
    (hV : LipschitzWith L V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x)
    {s : ℝ} (hs : 0 < s) (hKs : K * s ≤ 1)
    (x y : Fin n → Plane) (b : Fin n → C(I, Plane)) :
    let X (i : Fin n) := bridgePath 0 s (x i) (y i) (b i)
    Real.exp (∫ r in (0 : ℝ)..s, V (fun i => X i r)) ≤
      (1 + s * V (fun i => X i (s / 2))) +
        (K ^ 2 * s ^ 2 + s * ((L : ℝ) * ‖y - x‖ + min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖))) := by
  dsimp only
  let X (i : Fin n) := bridgePath 0 s (x i) (y i) (b i)
  let v (r : ℝ) := V (fun i => X i r)
  let J := ∫ r in (0 : ℝ)..s, v r
  have hm : Measurable v := hV.continuous.measurable.comp
    (Measurable.of_eval fun i => (X i).continuous.measurable)
  have hi := intervalIntegrable_of_bound hm (fun r => hK (fun i => X i r)) 0 s
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg hs.le fun _ _ => hV₀ _
  have hJK : J ≤ K * s := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := v) (C := K) (fun _ _ => hK _)
    rw [sub_zero, abs_of_nonneg hs.le] at hh
    exact (le_abs_self _).trans hh
  have hsq : J ^ 2 ≤ K ^ 2 * s ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hJ hJK _
  have hex := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hJ]; exact hJK.trans hKs))).2
  have hLip (r : ℝ) :
      v r ≤ v (s / 2) + ((L : ℝ) * ‖y - x‖ + min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖)) := by
    have hD := hV.norm_sub_le (fun i => X i r) (fun i => X i (s / 2))
    have hU := mul_le_mul_of_nonneg_left (bridgePath_displacement x y s r b) L.coe_nonneg
    have hA : v r - v (s / 2) ≤ (L : ℝ) * ‖y - x‖ + 2 * (L : ℝ) * Real.sqrt s * ‖b‖ := by
      have hh := (le_abs_self _).trans (hD.trans hU)
      change v r - v (s / 2) ≤ _ at hh
      rw [mul_add] at hh
      convert hh using 1; ring
    have hB : v r - v (s / 2) ≤ (L : ℝ) * ‖y - x‖ + K := by
      have hB₁ : v r ≤ K := (le_abs_self _).trans (hK _)
      have hB₂ : 0 ≤ v (s / 2) := hV₀ _
      have hB₃ : 0 ≤ (L : ℝ) * ‖y - x‖ := by positivity
      linarith only [hB₁, hB₂, hB₃]
    refine (sub_le_iff_le_add').mp ?_
    have ht := le_min hB hA
    rwa [← add_min] at ht
  have hJ' : J ≤ s * (v (s / 2) + ((L : ℝ) * ‖y - x‖ +
      min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖))) := by
    have hh := intervalIntegral.integral_mono_on hs.le hi intervalIntegrable_const
      (fun r _ => hLip r)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hh
  change Real.exp J ≤ (1 + s * v (s / 2)) + _
  rw [mul_add] at hJ'
  linarith only [hex, hsq, hJ']

private theorem mean_bridge_exp_le {n : ℕ} {V : (Fin n → Plane) → ℝ} {L : ℝ≥0}
    (hV : LipschitzWith L V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x)
    {s : ℝ} (hs : 0 < s) (hKs : K * s ≤ 1) (x y : Fin n → Plane) :
    let μ : Measure (Fin n → Path) := Measure.pi fun i => bridge 0 s (x i) (y i)
    (∫⁻ X, ENNReal.ofReal (Real.exp (∫ r in (0 : ℝ)..s, V (fun i => X i r))) ∂μ) ≤
      (∫⁻ X, ENNReal.ofReal (1 + s * V (fun i => X i (s / 2))) ∂μ) +
        ENNReal.ofReal (s * (K ^ 2 * s + (L : ℝ) * ‖y - x‖ + bridgeRemainder n K L s)) := by
  let μ : Measure (Fin n → C(I, Plane)) := Measure.pi fun _ => stdBridge
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let G (X : Fin n → Path) := ENNReal.ofReal (1 + s * V (fun i => X i (s / 2)))
  let B (b : Fin n → C(I, Plane)) := min K (2 * (L : ℝ) * Real.sqrt s * ‖b‖)
  let c := K ^ 2 * s + (L : ℝ) * ‖y - x‖
  let A (b : Fin n → C(I, Plane)) := fun i => bridgePath 0 s (x i) (y i) (b i)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hB (b : Fin n → C(I, Plane)) : 0 ≤ B b := le_min hK₀ (by positivity)
  have hA : Measurable A := by
    refine Measurable.of_eval fun i => ?_
    have hp : Measurable (fun b : C(I, Plane) => ((x i, y i), b)) := measurable_prodMk_left
    have hm : Measurable (bridgePath 0 s (x i) (y i)) := by
      simpa only [Function.comp_def] using (Measurability.measurable_bridgePath 0 s).comp hp
    exact hm.comp (measurable_pi_apply i)
  have hG : Measurable G :=
    (measurable_const.add ((measurable_potential_path hV.continuous.measurable).comp
      (measurable_id.prodMk measurable_const) |>.const_mul s)).ennreal_ofReal
  have hi : Integrable B μ := by
    refine (integrable_const K).mono' ((show Continuous B by unfold B; fun_prop).aestronglyMeasurable) ?_
    exact ae_of_all _ fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB b)]
      exact min_le_left _ _
  have hC : (∫⁻ b, ENNReal.ofReal (s * (c + B b)) ∂μ) =
      ENNReal.ofReal (s * (c + bridgeRemainder n K L s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (by exact ((integrable_const c).add hi).const_mul s)
      (ae_of_all _ fun b => mul_nonneg hs.le (add_nonneg hc (hB b))),
      integral_const_mul, integral_add (integrable_const c) hi, integral_const, probReal_univ, one_smul]
    rfl
  dsimp only
  rw [lintegral_pi_bridge 0 s x y (measurable_expIntegral hV.continuous.measurable 0 s),
    lintegral_pi_bridge 0 s x y hG, ← hC]
  have hGA : Measurable (fun b => G (A b)) := hG.comp hA
  change _ ≤ (∫⁻ b, G (A b) ∂μ) + ∫⁻ b, ENNReal.ofReal (s * (c + B b)) ∂μ
  rw [← lintegral_add_left hGA]
  apply lintegral_mono
  intro b
  change _ ≤ ENNReal.ofReal (1 + s * V (fun i => A b i (s / 2))) +
    ENNReal.ofReal (s * (c + B b))
  rw [← ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg hs.le (hV₀ _)))
    (mul_nonneg hs.le (add_nonneg hc (hB b)))]
  apply ENNReal.ofReal_le_ofReal
  convert bridge_exp_le hV hK hV₀ hs hKs x y b using 1
  dsimp only [c, B, A]
  ring

private theorem weighted_eval_kernel {n : ℕ} {s : ℝ} (hs : 0 < s)
    (α : Fin n → Plane) (x y : Fin n → Plane) {w : (Fin n → Plane) → ℝ≥0∞}
    (hw : Measurable w) :
    freeDensity α s x y *
      (∫⁻ X, w (fun i => X i (s / 2)) ∂Measure.pi (fun i => bridge 0 s (x i) (y i))) =
      ∫⁻ z, freeDensity α (s / 2) x z * (w z * freeDensity α (s / 2) z y) := by
  have hr : 0 < s / 2 := by positivity
  have hrs : s / 2 < s := by linarith
  have hq : freeDensity α s x y ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  rw [lintegral_bridge_eval hr hrs x y hw, ← lintegral_const_mul' _ _ hq]
  refine lintegral_congr fun z => ?_
  rw [← mul_assoc]
  have he := drift_joinDensity hr hrs α x y z
  rw [show s - s / 2 = s / 2 by ring] at he
  change freeDensity α s x y * joinDensityPi 0 (s / 2) s x y z =
    freeDensity α (s / 2) x z * freeDensity α (s / 2) z y at he
  rw [he, mul_assoc, mul_comm (freeDensity α (s / 2) z y)]

/-- The Feynman–Kac kernel is bounded by the split kernel plus a Gaussian error of order (o(s)). -/
public theorem kernel_le_split_add_error {n : ℕ} {V : (Fin n → Plane) → ℝ} {L : ℝ≥0}
    (hV : LipschitzWith L V) {K : ℝ} (hK : ∀ x, |V x| ≤ K) (hV₀ : ∀ x, 0 ≤ V x)
    (α : Fin n → Plane) :
    ∃ D : ℝ → ℝ, Tendsto D (𝓝 0) (𝓝 0) ∧ (∀ s ≥ 0, 0 ≤ D s) ∧
      ∀ s > 0, K * s ≤ 1 → ∀ x y,
        feynmanKacKernel V α s x y ≤
          (∫⁻ z, freeDensity α (s / 2) x z *
            (ENNReal.ofReal (1 + s * V z) * freeDensity α (s / 2) z y)) +
          ENNReal.ofReal (s * D s) * freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y := by
  let D (s : ℝ) := (2 : ℝ) ^ n * (K ^ 2 * s + bridgeRemainder n K L s +
      (L : ℝ) * (2 * Real.sqrt s + s * ‖α‖))
  have hK₀ : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hD₀ (s : ℝ) (hs : 0 ≤ s) : 0 ≤ D s := by
    have := bridgeRemainder_nonneg n hK₀ L s
    dsimp only [D]
    positivity
  have hD : Tendsto D (𝓝 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0) := tendsto_id
    have hsqrt := (Real.continuous_sqrt.tendsto 0)
    simpa only [D, Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
      (((hid.const_mul (K ^ 2)).add (bridgeRemainder_tendsto n hK₀ L)).add
        (((hsqrt.const_mul 2).add (hid.mul_const ‖α‖)).const_mul (L : ℝ))).const_mul ((2 : ℝ) ^ n)
  refine ⟨D, hD, hD₀, fun s hs hKs x y => ?_⟩
  let w (z : Fin n → Plane) := ENNReal.ofReal (1 + s * V z)
  have hw : Measurable w := (measurable_const.add (hV.continuous.measurable.const_mul s)).ennreal_ofReal
  let q := freeDensity α s x y
  let Q := freeDensity ((2⁻¹ : ℝ) • α) (2 * s) x y
  let C := K ^ 2 * s + bridgeRemainder n K L s
  have hC : 0 ≤ C := add_nonneg (by positivity) (bridgeRemainder_nonneg n hK₀ L s)
  have hSC : 0 ≤ s * C := mul_nonneg hs.le hC
  have hSL : 0 ≤ s * (L : ℝ) := by positivity
  have hErr : q * ENNReal.ofReal (s * (K ^ 2 * s + (L : ℝ) * ‖y - x‖ +
      bridgeRemainder n K L s)) ≤ ENNReal.ofReal (s * D s) * Q := by
    have hsplit : s * (K ^ 2 * s + (L : ℝ) * ‖y - x‖ + bridgeRemainder n K L s) =
        s * C + (s * (L : ℝ)) * ‖y - x‖ := by dsimp only [C]; ring
    rw [hsplit, ENNReal.ofReal_add hSC (mul_nonneg hSL (norm_nonneg _)),
      ENNReal.ofReal_mul hSL, mul_add]
    calc
      _ = ENNReal.ofReal (s * C) * q +
          ENNReal.ofReal (s * (L : ℝ)) * (ENNReal.ofReal ‖y - x‖ * q) := by ac_rfl
      _ ≤ ENNReal.ofReal (s * C) * (ENNReal.ofReal ((2 : ℝ) ^ n) * Q) +
          ENNReal.ofReal (s * (L : ℝ)) *
            (ENNReal.ofReal ((2 : ℝ) ^ n * (2 * Real.sqrt s + s * ‖α‖)) * Q) :=
        add_le_add (mul_le_mul' le_rfl (freeDensity_widen α hs x y))
          (mul_le_mul' le_rfl (displacement_freeDensity α hs x y))
      _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul hSC,
          ← ENNReal.ofReal_mul hSL, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        dsimp only [C, D]
        ring
  unfold feynmanKacKernel
  change q * _ ≤ _
  refine (mul_le_mul' le_rfl (mean_bridge_exp_le hV hK hV₀ hs hKs x y)).trans ?_
  rw [mul_add, weighted_eval_kernel hs α x y hw]
  exact add_le_add le_rfl hErr

end KPZ.Foundations.FormBound
