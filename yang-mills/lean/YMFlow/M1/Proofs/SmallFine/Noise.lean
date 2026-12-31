module

public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Defs.Joint
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Misc.Misc04

/-!
# SmallFine, helper: the noise bound of Step 1 (note:1509)

`noiseLaw N γ` has the density `Z⁻¹ exp(-γ ρ)` with respect to Haar measure, `ρ = |·|²/2`, and
`Z ≥ e^{-1/2} Haar{|V| ≤ γ^{-1/2}} ≥ e^{-1/2} c γ^{-(N²-1)/2}` (the third fact of Statement 2.8), so
`P[|ζ| > θ] ≤ (e^{1/2}/c) γ^{(N²-1)/2} exp(-γθ²/2)`. And the measure of the cylinder events of
the product space of one step.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

open MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- **The noise bound** (note:1509). -/
theorem noiseLaw_tail {c : ℝ} (hc : 0 < c)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 2 →
      ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r})
    {γ : ℝ} (hγ : 1 / 4 ≤ γ) {θ : ℝ} (hθ : 0 < θ) :
    noiseLaw N γ {V | θ < absSU V} ≤
      ENNReal.ofReal (Real.exp (1 / 2) / c * Real.sqrt γ ^ (N ^ 2 - 1) *
        Real.exp (-(γ * θ ^ 2 / 2))) := by
  haveI := isProbabilityMeasure_haarSU N
  have hγ0 : 0 < γ := by linarith
  set w : SU N → ℝ≥0∞ := fun V => ENNReal.ofReal (Real.exp (-γ * rho V)) with hw
  set Z : ℝ≥0∞ := ∫⁻ V, w V ∂haarSU N with hZ
  have hS : MeasurableSet {V : SU N | θ < absSU V} := measurableSet_lt measurable_const Lib.Gaussian.measurable_absSU
  have hT : ∀ r : ℝ, MeasurableSet {V : SU N | absSU V ≤ r} := fun r =>
    measurableSet_le Lib.Gaussian.measurable_absSU measurable_const
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ0
  set r : ℝ := (Real.sqrt γ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hsq
  have hr2 : r ≤ 2 := by
    have : 1 / 2 ≤ Real.sqrt γ := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hγ
    rw [hr, inv_le_comm₀ hsq (by norm_num)]
    linarith
  -- numerator
  have hnum : ∫⁻ V in {V : SU N | θ < absSU V}, w V ∂haarSU N ≤
      ENNReal.ofReal (Real.exp (-(γ * θ ^ 2 / 2))) := by
    calc ∫⁻ V in {V : SU N | θ < absSU V}, w V ∂haarSU N
        ≤ ∫⁻ _ in {V : SU N | θ < absSU V}, ENNReal.ofReal (Real.exp (-(γ * θ ^ 2 / 2))) ∂haarSU N := by
          refine setLIntegral_mono' hS fun V hV => ?_
          simp only [hw]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [Lib.Misc.rho_eq_absSU_sq]
          have : θ ^ 2 ≤ absSU V ^ 2 := by
            have : θ < absSU V := hV
            nlinarith
          nlinarith
      _ = ENNReal.ofReal (Real.exp (-(γ * θ ^ 2 / 2))) * haarSU N {V : SU N | θ < absSU V} := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (Real.exp (-(γ * θ ^ 2 / 2))) * 1 :=
          mul_le_mul_right (prob_le_one) _
      _ = _ := mul_one _
  -- denominator
  have hden : ENNReal.ofReal (Real.exp (-(1 / 2)) * (c * r ^ (N ^ 2 - 1))) ≤ Z := by
    have h1 : ∫⁻ V in {V : SU N | absSU V ≤ r}, w V ∂haarSU N ≤ Z :=
      setLIntegral_le_lintegral _ _
    refine le_trans ?_ h1
    calc ENNReal.ofReal (Real.exp (-(1 / 2)) * (c * r ^ (N ^ 2 - 1)))
        = ENNReal.ofReal (Real.exp (-(1 / 2))) * ENNReal.ofReal (c * r ^ (N ^ 2 - 1)) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (Real.exp (-(1 / 2))) * haarSU N {V | absSU V ≤ r} :=
          mul_le_mul_right (hball r hr0 hr2) _
      _ = ∫⁻ _ in {V : SU N | absSU V ≤ r}, ENNReal.ofReal (Real.exp (-(1 / 2))) ∂haarSU N := by
          rw [setLIntegral_const]
      _ ≤ _ := by
          refine setLIntegral_mono' (hT r) fun V hV => ?_
          simp only [hw]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [Lib.Misc.rho_eq_absSU_sq]
          have h0 : absSU V ^ 2 ≤ r ^ 2 := by
            have : absSU V ≤ r := hV
            have := Real.sqrt_nonneg (2 * rho V)
            exact pow_le_pow_left₀ (by simp [absSU]) hV 2
          have hr2' : γ * r ^ 2 = 1 := by
            rw [hr, inv_pow, Real.sq_sqrt hγ0.le]; field_simp
          nlinarith
  -- put together
  have hB : 0 < Real.exp (-(1 / 2)) * (c * r ^ (N ^ 2 - 1)) := by positivity
  change (Z⁻¹ • (haarSU N).withDensity w) {V : SU N | θ < absSU V} ≤ _
  rw [Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul]
  calc Z⁻¹ * ∫⁻ V in {V : SU N | θ < absSU V}, w V ∂haarSU N
      ≤ (ENNReal.ofReal (Real.exp (-(1 / 2)) * (c * r ^ (N ^ 2 - 1))))⁻¹ *
          ENNReal.ofReal (Real.exp (-(γ * θ ^ 2 / 2))) :=
        mul_le_mul' (ENNReal.inv_le_inv.2 hden) hnum
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos hB, ← ENNReal.ofReal_mul (inv_pos.2 hB).le]
      congr 1
      rw [hr, inv_pow, Real.exp_neg, mul_inv, mul_inv, inv_inv, inv_inv]
      ring

/-- The marginal of the noise field at one link. -/
theorem noiseField_eval {L : ℕ+} (γ : ℝ) (e : Link (Torus L)) {T : Set (SU N)}
    (hT : MeasurableSet T) : noiseField N L γ {ζ | ζ e ∈ T} = noiseLaw N γ T := by
  classical
  have h := Measure.pi_map_eval (μ := fun _ : Link (Torus L) => noiseLaw N γ) e
  have h2 : noiseField N L γ {ζ | ζ e ∈ T} =
      ((noiseField N L γ).map (Function.eval e)) T := by
    rw [Measure.map_apply (measurable_pi_apply e) hT]; rfl
  rw [h2]
  change ((Measure.pi fun _ : Link (Torus L) => noiseLaw N γ).map (Function.eval e)) T = _
  rw [h, Finset.prod_eq_one (fun j _ => measure_univ), one_smul]

end YMFlow.M1.SmallFine
