module

public import KPZ.Proofs.Sec06.FirstOrder.Density
public import KPZ.Statements.Foundations.Stationary
import KPZ.Proofs.Foundations.Flow.Tools.HeightLaw
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import Mathlib.MeasureTheory.Integral.Prod
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# Stationary average of the error in the cross bracket

At fixed cutoff and period the uniform pointwise second moment and the
exponential oscillation moment give the averaged error in
the proof of Lemma 6.9. Young's inequality uses the factor `√v`.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.FirstOrder

private theorem weighted_height_average {μ : Measure Height} [IsProbabilityMeasure μ]
    {A D r : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hexp : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) ≤ ENNReal.ofReal A)
    (hheight : ∀ z : Plane, (∫⁻ h : Height, ENNReal.ofReal (|h z| ^ (2 : ℕ)) ∂μ) ≤
      ENNReal.ofReal ((D * r) ^ 2))
    (ν : Measure Plane) [IsProbabilityMeasure ν] :
    Integrable (fun h : Height => ∫ z, Real.exp (osc h) * |h z| ∂ν) μ ∧
    (∫ h : Height, ∫ z, Real.exp (osc h) * |h z| ∂ν ∂μ) ≤ (r * (A + D ^ 2)) / 2 := by
  let f (h : Height) (z : Plane) := Real.exp (osc h) * |h z|
  have hf : Measurable (Function.uncurry f) :=
    ((Foundations.Tools.measurable_osc.comp measurable_fst).exp).mul
      ((continuous_abs.comp continuous_eval).measurable)
  have hf0 (h : Height) (z : Plane) : 0 ≤ f h z := by dsimp [f]; positivity
  have hlin (z : Plane) : (∫⁻ h, ENNReal.ofReal (f h z) ∂μ) ≤
      ENNReal.ofReal (r * (A + D ^ 2) / 2) := by
    have hm₁ : Measurable (fun h : Height => ENNReal.ofReal (r / 2 * Real.exp (2 * osc h))) :=
      (measurable_const.mul (Foundations.Tools.measurable_osc.const_mul 2).exp).ennreal_ofReal
    calc
      _ ≤ ∫⁻ h, ENNReal.ofReal (r / 2 * Real.exp (2 * osc h)) +
        ENNReal.ofReal ((2 * r)⁻¹ * |h z| ^ (2 : ℕ)) ∂μ := by
        apply lintegral_mono
        intro h
        dsimp only [f]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [inv_mul_eq_div, add_div' _ _ _ (by positivity : 0 < 2 * r).ne',
          le_div_iff₀ (show 0 < 2 * r by positivity)]
        rw [two_mul (osc h), Real.exp_add, ← pow_two]
        nlinarith only [sq_nonneg (r * Real.exp (osc h) - |h z|)]
      _ ≤ _ := by
        have hmeas : Measurable (fun h : Height => ENNReal.ofReal (|h z| ^ (2 : ℕ))) :=
          ((continuous_abs.comp (continuous_eval_const z)).measurable.pow_const 2).ennreal_ofReal
        rw [lintegral_add_left hm₁, show (fun h : Height => ENNReal.ofReal (r / 2 * Real.exp (2 * osc h))) =
          (fun h : Height => ENNReal.ofReal (r / 2) * ENNReal.ofReal (Real.exp (2 * osc h))) by
            funext h; rw [ENNReal.ofReal_mul (by positivity)],
          show (fun h : Height => ENNReal.ofReal ((2 * r)⁻¹ * |h z| ^ (2 : ℕ))) =
          (fun h : Height => ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal (|h z| ^ (2 : ℕ))) by
            funext h; rw [ENNReal.ofReal_mul (by positivity)],
          lintegral_const_mul _ ((Foundations.Tools.measurable_osc.const_mul 2).exp.ennreal_ofReal),
          lintegral_const_mul _ hmeas]
        calc
          _ ≤ ENNReal.ofReal (r / 2) * ENNReal.ofReal A +
              ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal ((D * r) ^ 2) :=
            by gcongr; exact hheight z
          _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            field_simp
  have hbound : (∫⁻ p, ENNReal.ofReal (Function.uncurry f p) ∂μ.prod ν) ≤
      ENNReal.ofReal (r * (A + D ^ 2) / 2) := by
    rw [lintegral_prod_symm _ hf.ennreal_ofReal.aemeasurable]
    exact (lintegral_mono hlin).trans_eq (by simp)
  have hi : Integrable (Function.uncurry f) (μ.prod ν) := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Function.uncurry, Real.norm_of_nonneg (hf0 _ _)]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi.integral_prod_left, ?_⟩
  change (∫ h, ∫ z, Function.uncurry f (h, z) ∂ν ∂μ) ≤ _
  rw [← integral_prod _ hi]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => hf0 p.1 p.2)).trans_le hbound)

public theorem stationary_pairing_integrable (η : Mollifier) {l : ℝ≥0∞}
    {d v s : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} [IsProbabilityMeasure μ] (hμ : ∀ᵐ h : Height ∂μ, IsPeriodic l h)
    (hs : 0 < s) (x y : Plane) :
    Integrable (fun h : Height => pairing η d v l (maximiser s h x) (maximiser s h y)) μ := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let F : Height → (ℝ × Height) × (Plane × Plane) := fun h => ((s, h), (x, y))
  have hF : Measurable F := (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hQm := (Foundations.maximiserMeasurable.2.2.1 η d v l hd hl).comp hF
  refine Integrable.of_bound hQm.aestronglyMeasurable (v * rescale d η.autocorr 0) ?_
  filter_upwards [hμ] with h hh
  obtain ⟨M, hM⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt (h := h) hh
  let (z : Plane) : IsProbabilityMeasure (maximiser s h z) :=
    Foundations.HeightHeat.maximiser_probability hs h.continuous.measurable
      (fun z => (le_abs_self _).trans (hM z)) z
  obtain ⟨h0, hb⟩ := pairing_bound η hd hv hdl (maximiser s h x) (maximiser s h y)
  change ‖pairing η d v l (maximiser s h x) (maximiser s h y)‖ ≤ _
  rwa [Real.norm_of_nonneg h0]

private theorem stationary_pairing_error_aux (η : Mollifier) {l : ℝ≥0∞}
    {d v s : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ) (hs : 0 < s) (x y : Plane)
    {A D r : ℝ} (hA : 0 ≤ A) (hr : 0 < r)
    (hexp : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) ≤ ENNReal.ofReal A)
    (hheight : ∀ z : Plane, (∫⁻ h : Height, ENNReal.ofReal (|h z| ^ (2 : ℕ)) ∂μ) ≤
      ENNReal.ofReal ((D * r) ^ 2)) :
    |(∫ h : Height, pairing η d 1 l (maximiser s h x) (maximiser s h y) ∂μ) -
      pairing η d 1 l (freeEndpoint s x) (freeEndpoint s y)| ≤
        2 * rescale d η.autocorr 0 * (A + D ^ 2) * r := by
  let : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let W := rescale d η.autocorr 0
  have hW : 0 ≤ W := by
    obtain ⟨h0, h1⟩ := moments_periodized_pairPotential_bounds η hd zero_le_one hl hdl 0
    exact h0.trans (by simpa only [one_mul] using h1)
  let (z : Plane) : IsProbabilityMeasure (freeEndpoint s z) := freeEndpoint_probability hs z
  have hDx := weighted_height_average hA hr hexp hheight (freeEndpoint s x)
  have hDy := weighted_height_average hA hr hexp hheight (freeEndpoint s y)
  let Q := fun h : Height => pairing η d 1 l (maximiser s h x) (maximiser s h y)
  let q := pairing η d 1 l (freeEndpoint s x) (freeEndpoint s y)
  have hp : ∀ᵐ h : Height ∂μ, IsPeriodic l h := hμ.2.1.mono fun _ hh => hh.1
  have hQ : Integrable Q μ := stationary_pairing_integrable η hd zero_le_one hdl hlt hp hs x y
  change |(∫ h, Q h ∂μ) - q| ≤ _
  have hq : (∫ _ : Height, q ∂μ) = q := by simp
  rw [← hq, ← integral_sub hQ (integrable_const q)]
  calc
    _ ≤ ∫ h : Height, |Q h - q| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) (fun h => Q h - q)
    _ ≤ ∫ h : Height, 2 * W * ((∫ z, Real.exp (osc h) * |h z| ∂freeEndpoint s x) +
        (∫ z, Real.exp (osc h) * |h z| ∂freeEndpoint s y)) ∂μ := by
      refine integral_mono_ae (hQ.sub (integrable_const q)).abs ((hDx.1.add hDy.1).const_mul _) ?_
      filter_upwards [hμ.2.1] with h hh
      exact pairing_density_error η hd hdl hlt hh.1 hh.2 hs x y
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hDx.1 hDy.1]
      calc
        _ ≤ 2 * W * (r * (A + D ^ 2) / 2 + r * (A + D ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hDx.2 hDy.2) (by positivity)
        _ = _ := by change _ = 2 * W * (A + D ^ 2) * r; ring

public theorem stationary_pairing_error (η : Mollifier) {l : ℝ≥0∞}
    {d : ℝ} (hd : 0 < d) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hM : Foundations.StationaryMoments.Stmt) (hS : Foundations.StationarySmallStrength.Stmt) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v : ℝ}, 0 < v → v ≤ 1 →
      ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ → ∀ {s : ℝ}, 0 < s →
        ∀ x y : Plane,
          let Q := fun h : Height => pairing η d 1 l (maximiser s h x) (maximiser s h y)
          |(∫ h, Q h ∂μ) - pairing η d 1 l (freeEndpoint s x) (freeEndpoint s y)| ≤
            B * Real.sqrt v := by
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨A, hA⟩ := hM η d l hd hdl hlt 0 2 1 (by norm_num)
  obtain ⟨D, hD⟩ := hS η d l hd hdl hlt 2 (by norm_num)
  let W := rescale d η.autocorr 0
  have hW : 0 ≤ W := by
    obtain ⟨h0, h1⟩ := moments_periodized_pairPotential_bounds η hd zero_le_one hl hdl 0
    exact h0.trans (by simpa only [one_mul] using h1)
  refine ⟨2 * W * (max A 0 + D ^ 2), by positivity, ?_⟩
  intro v hv hv1 μ hμ s hs x y
  let : IsProbabilityMeasure μ := hμ.1
  let r := Real.sqrt v
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  have hexp : (∫⁻ h : Height, ENNReal.ofReal (Real.exp (2 * osc h)) ∂μ) ≤ ENNReal.ofReal (max A 0) := by
    refine (lintegral_mono ?_).trans ((hA v hv.le hv1 μ hμ).2.trans ?_)
    · exact fun _ => le_add_right le_rfl
    · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hheight z : (∫⁻ h : Height, ENNReal.ofReal (|h z| ^ (2 : ℕ)) ∂μ) ≤
      ENNReal.ofReal ((D * r) ^ 2) := by
    simpa only [← Real.rpow_natCast, Nat.cast_ofNat] using hD v hv hv1 μ hμ z
  exact stationary_pairing_error_aux η hd hdl hlt hμ hs x y (le_max_right A 0) hr hexp hheight

end KPZ.FirstOrder
