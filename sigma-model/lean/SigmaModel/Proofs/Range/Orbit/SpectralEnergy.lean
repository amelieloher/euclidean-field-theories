module

public import SigmaModel.Statements.Range.Spectral
public import SigmaModel.Proofs.Range.Orbit.GraphOrbit
public import SigmaModel.Proofs.Range.Orbit.SpectralCutoff
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime

/-!
# RelaxSpectralEnergy
P2:L6576–6579. The weighted multiplier is bounded on the supplied spectrum
by the unweighted energy at half time, which integrates by L7451, L7468.
-/

public section

open MeasureTheory Set RCLike
open scoped NNReal InnerProductSpace

namespace SigmaModel

open Bg.Spectrum Bg.HeatCalculus RangeOrbit

namespace RangeOrbit

private noncomputable def rate (t : ℝ) (r : ℝ≥0) : ℝ :=
  (r : ℝ) * Real.exp (-t * (r : ℝ))

private theorem rate_eq {t : ℝ} (ht : 0 ≤ t) :
    (fun r => (rate t r : ℂ)) = fun r : ℝ≥0 => (r : ℂ) * Bg.Spectrum.heatSymbol t r := by
  funext r
  simp only [rate, Bg.Spectrum.heatSymbol, max_eq_left ht, Complex.ofReal_mul]

private theorem rate_isSymbol {t : ℝ} (ht : 0 < t) :
    IsSymbol (fun r => (rate t r : ℂ)) := by
  apply realSymbol (by unfold rate; fun_prop) t⁻¹
  intro r
  have hnon : 0 ≤ rate t r := by
    unfold rate
    positivity
  rw [abs_of_nonneg hnon, rate, neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  calc
    (r : ℝ) = t⁻¹ * (t * (r : ℝ)) := by rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ ≤ t⁻¹ * Real.exp (t * (r : ℝ)) := by
      gcongr
      linarith [Real.add_one_le_exp (t * (r : ℝ))]

private theorem weighted_rate_le {g v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t)
    (r : ℝ≥0) (hr : g ≤ (r : ℝ)) :
    Real.exp ((g - v) * t) * rate (2 * t) r ≤ rate t r := by
  unfold rate
  rw [← mul_assoc, mul_comm (Real.exp ((g - v) * t)) (r : ℝ), mul_assoc,
    ← Real.exp_add]
  gcongr
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hr), mul_nonneg ht.le hv]

private theorem weighted_pairing_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsCalculus P) (f : E) {g v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t)
    (hf : P (fun r => if (r : ℝ) < g then 1 else 0) f = 0) :
    Real.exp ((g - v) * t) * re ⟪f, P (fun r => (rate (2 * t) r : ℂ)) f⟫_ℂ ≤
      re ⟪f, P (fun r => (rate t r : ℂ)) f⟫_ℂ := by
  let c := Real.exp ((g - v) * t)
  have ht' : 0 < 2 * t := by positivity
  have hm : IsSymbol (fun r => ((c * rate (2 * t) r : ℝ) : ℂ)) := by
    simpa only [Complex.ofReal_mul] using
      symbolMul (symbolConst (c : ℂ)) (rate_isSymbol ht')
  let s : Set ℝ≥0 := {r | (r : ℝ) < g}
  classical
  have hs : MeasurableSet s := measurableSet_lt measurable_coe_nnreal_real measurable_const
  have hnull : P (fun r => if r ∈ s then 1 else 0) f = 0 := by
    rw [show (fun r => if r ∈ s then (1 : ℂ) else 0) =
      (fun r : ℝ≥0 => if (r : ℝ) < g then (1 : ℂ) else 0) by
        funext r
        by_cases hr : (r : ℝ) < g <;> simp [s, hr]]
    exact hf
  have h := calculusRealOrder_off_set hP hs f hnull hm (rate_isSymbol ht)
    (fun r hr => weighted_rate_le hv ht r (le_of_not_gt hr))
  simp only [Complex.ofReal_mul] at h
  rw [hP.smul _ _ (rate_isSymbol ht'), smul_apply, inner_smul_right] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    RCLike.re_to_complex, c] using h

variable {ι : Type} [MeasurableSpace ι] {n : ℕ} {μ : Measure (Config ι n)}
  {P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ}

/-- The energy identity of smoothing, with the gradient supplied by the orbit. -/
private theorem orbit_energy (hP : IsFormCalculus (gradGraph μ) P)
    (hheat : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {f : FunL2 μ} {U : ℝ → FormL2 μ} (hU : IsRelaxHeatOrbit f U) {t : ℝ} (ht : 0 < t) :
    ‖U t‖ ^ 2 = re ⟪f, P (fun r => (rate (2 * t) r : ℂ)) f⟫_ℂ := by
  obtain ⟨d, hd, _, he, _⟩ :=
    Bg.SpectrumSmoothing.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP t f ht
  have hu := hU.2 t ht
  rw [hheat t] at hu
  have h := graph_value_unique hP.graph.single_valued hu hd
  rw [h, rate_eq (by positivity : 0 ≤ 2 * t)]
  exact he

private theorem weighted_orbit_energy_le (hP : IsFormCalculus (gradGraph μ) P)
    (hheat : ∀ t, heat μ t = Bg.Spectrum.heat P t)
    {g v : ℝ} (hv : 0 ≤ v) {f : FunL2 μ} {U : ℝ → FormL2 μ}
    (hf : RelaxSpectralSupport P g f) (hU : IsRelaxHeatOrbit f U) {t : ℝ} (ht : 0 < t) :
    Real.exp ((g + v) * t) * ‖(Real.exp (-v * t) : ℂ) • U t‖ ^ 2 ≤
      re ⟪f, P (fun r => (rate t r : ℂ)) f⟫_ℂ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  norm_num only [Nat.cast_ofNat]
  rw [show (g + v) * t + (2 : ℝ) * (-v * t) = (g - v) * t by ring,
    orbit_energy hP hheat hU ht]
  exact weighted_pairing_le hP.calculus f hv ht hf

private theorem half_time_energy_integral (hP : IsFormCalculus (gradGraph μ) P)
    (f : FunL2 μ) :
    let B := fun t : ℝ => re ⟪f, P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) f⟫_ℂ
    IntegrableOn B (Ioi 0) ∧ (∫ t in Ioi 0, B t) ≤ ‖f‖ ^ 2 := by
  let A := fun t : ℝ =>
    re ⟪f, P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol (2 * t) r) f⟫_ℂ
  have hA : IntegrableOn A (Ioi 0) ∧ (∫ t in Ioi 0, A t) ≤ ‖f‖ ^ 2 / 2 :=
    Bg.SpectrumEnergyIntegral.proof (FunL2 μ) (FormL2 μ) (gradGraph μ) P hP f
  have heq (t : ℝ) : 2 * ((2 : ℝ)⁻¹ * t) = t := by ring
  dsimp only
  have hscale := (integrableOn_Ioi_comp_mul_left_iff A 0
    (show 0 < (1 / 2 : ℝ) by norm_num)).2
  simp only [mul_zero] at hscale
  have hi := hscale hA.1
  have hint := integral_comp_mul_left_Ioi A 0 (show 0 < (1 / 2 : ℝ) by norm_num)
  simp only [mul_zero, one_div, inv_inv, smul_eq_mul] at hint
  simp only [A, one_div, heq] at hi hint
  refine ⟨hi, ?_⟩
  rw [hint]
  linarith [hA.2]

end RangeOrbit

theorem RelaxSpectralEnergy.proof : RelaxSpectralEnergy.Stmt := by
  intro ι _ _ _ n μ P hP hheat g v _ hv _ f U hf hU
  let E := fun t => Real.exp ((g + v) * t) * ‖(Real.exp (-v * t) : ℂ) • U t‖ ^ 2
  let B := fun t : ℝ => re ⟪f, P (fun r => (r : ℂ) * Bg.Spectrum.heatSymbol t r) f⟫_ℂ
  change IntegrableOn E (Ioi 0) ∧ (∫ t in Ioi 0, E t) ≤ ‖f‖ ^ 2
  have hB : IntegrableOn B (Ioi 0) ∧ (∫ t in Ioi 0, B t) ≤ ‖f‖ ^ 2 :=
    half_time_energy_integral hP f
  have hUc := hU.1
  have hEc : ContinuousOn E (Ioi 0) := by
    unfold E
    fun_prop
  have hEpos (t : ℝ) : 0 ≤ E t := by unfold E; positivity
  have hle : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), E t ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    unfold B
    rw [← rate_eq ht.le]
    exact weighted_orbit_energy_le hP hheat hv hf hU ht
  have hi : IntegrableOn E (Ioi 0) :=
    hB.1.mono' (hEc.aestronglyMeasurable measurableSet_Ioi)
      (hle.mono fun t ht => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hEpos t)] using ht)
  exact ⟨hi, (integral_mono_ae hi hB.1 hle).trans hB.2⟩

end SigmaModel
