module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.SHF.Fluctuations.DiskMass.UpperLp
import KPZ.Proofs.SHF.Fluctuations.DiskMass.LowerLp
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Growth
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Lp
import KPZ.Proofs.SHF.Transfer.Basic

/-!
# Lemma 6.2(i) of the SHF paper

Source: `paper-shf/sections/06-fluctuations.tex:89` and `06:118-122`, `06:137`:
"`D_T(d√T) ≥ -log(d²T) + D_T(1)` ... By Steps 2 and 3 and `log T ≤ CA(T)`, this gives the second
bound of (i), and with (e.ball.lower) and (e.ball.upper) the first."

* `diskLog_ge`: `D_T(d√T) ≥ D_T(1) - log(d²T)` almost surely, for `d√T ≥ 1`.
* `diskMass_partOne`: both bounds of (i), with `T₁(d) = max 3 d⁻²`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- **`D_T(d√T) ≥ D_T(1) - log(d²T)`** for `d√T ≥ 1`, almost surely. -/
theorem diskLog_ge (hξ : IsWhiteNoise ⊤ ξ P) {ε : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) {a T : ℝ}
    (ha : 0 < a) (hT : 0 < T) (h1 : 1 ≤ a * Real.sqrt T) :
    ∀ᵐ ω ∂P, diskLog (kernelFlow η ε v ξ) T 1 ω - Real.log (a ^ 2 * T) ≤
      diskLog (kernelFlow η ε v ξ) T (a * Real.sqrt T) ω := by
  have hq : 0 < a * Real.sqrt T := by linarith
  filter_upwards [ae_disk_lt_top η hξ hε hv hT hq] with ω hω
  have hc : 0 < a ^ 2 * T := by positivity
  set M1 := ∫⁻ z, ENNReal.ofReal (uniformDisk 1 z.1) ∂(kernelFlow η ε v ξ 0 T ω)
  set Mq := ∫⁻ z, ENNReal.ofReal (uniformDisk (a * Real.sqrt T) z.1) ∂(kernelFlow η ε v ξ 0 T ω)
  have hle : ENNReal.ofReal (a ^ 2 * T)⁻¹ * M1 ≤ Mq := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    exact ENNReal.ofReal_le_ofReal (uniformDisk_ge ha hT h1 z.1)
  have hM1 : 0 < M1 := disk_pos η hξ hε hv hT one_pos ω
  have hM1t : M1 ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω.ne) (by
      calc M1 = ENNReal.ofReal (a ^ 2 * T) * (ENNReal.ofReal (a ^ 2 * T)⁻¹ * M1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
              ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (a ^ 2 * T) * Mq := by gcongr)
  have hM1r : 0 < M1.toReal := ENNReal.toReal_pos hM1.ne' hM1t
  have hreal : (a ^ 2 * T)⁻¹ * M1.toReal ≤ Mq.toReal := by
    have := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM1t)
      hω.ne).2 hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hc.le)] at this
  unfold diskLog
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (inv_pos.2 hc).ne' hM1r.ne', Real.log_inv] at hlog
  linarith

/-- **Lemma 6.2(i).** -/
theorem diskMass_partOne : ∃ Cp : ℝ → ℝ, (∀ p, 0 < Cp p) ∧
    ∀ d : ℝ, 0 < d → ∃ T₁ : ℝ, ∃ Cpd : ℝ → ℝ, (∀ p, 0 < Cpd p) ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, T₁ ≤ T →
      ∀ p : ℝ, 1 ≤ p →
        eLpNorm (fun ω => diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω -
            velocity η (refCutoff v) v P ξ * T) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cpd p * twoEndedGrowthSize η (refCutoff v) v P ξ T) ∧
        eLpNorm (fun ω => max (velocity η (refCutoff v) v P ξ * T -
            diskLog (kernelFlow η (refCutoff v) v ξ) T 1 ω) 0) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (Cpd p * twoEndedGrowthSize η (refCutoff v) v P ξ T) ∧
        eLpNorm (fun ω => max (velocity η (refCutoff v) v P ξ * T -
            diskLog (kernelFlow η (refCutoff v) v ξ) T 1 ω) 0) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal ((Cp p) * twoEndedGrowthSize η (refCutoff v) v P ξ T) := by
  choose Cl hCl0 hCl using lower_lp η
  choose Cu hCu0 hCu using upper_lp η
  obtain ⟨CG, hCG, hgrowth⟩ := growth_bounds η
  refine ⟨Cl, hCl0, fun d hd => ?_⟩
  set cd := |Real.log (2 * Real.exp (d ^ 2 / 2) / d ^ 2 * 4)| with hcd
  refine ⟨max 3 (d ^ 2)⁻¹, fun p => cd + Cu p * CG + Cl p + |Real.log (d ^ 2)| + CG,
    fun p => by have := hCu0 p; have := hCl0 p; positivity, ?_⟩
  intro v hv hv1 Ω _ P _ ξ hξ T hT p hp
  have hwn := hξ.toIsWhiteNoise
  set ε := refCutoff v with hεdef
  have hε : 0 < ε := Real.exp_pos _
  set γ := velocity η ε v P ξ
  set A := twoEndedGrowthSize η ε v P ξ with hAdef
  have hA1 : ∀ t, 1 ≤ A t := fun t => Transfer.one_le_twoEndedGrowthSize η ε v P ξ t
  have hT3 : 3 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hdT : 1 ≤ d ^ 2 * T := by
    have := (le_max_right _ _).trans hT
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at this
    linarith
  have h1 : 1 ≤ d * Real.sqrt T := by
    have hs : (d * Real.sqrt T) ^ 2 = d ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT0.le]
    nlinarith [Real.sqrt_nonneg T, mul_pos hd (Real.sqrt_pos.2 hT0)]
  obtain ⟨hgA, -, hgC⟩ := hgrowth Ω P ξ hwn v hv hv1
  have hlow := hCl p hp v hv hv1 Ω P ξ hξ T hT3
  have hup := hCu p hp d hd v hv hv1 Ω P ξ hξ T (by linarith)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  set D := diskLog (kernelFlow η ε v ξ) T (d * Real.sqrt T)
  set D1 := diskLog (kernelFlow η ε v ξ) T 1
  have hDm : Measurable D := (measurable_disk η hwn hε hv.le hT0 _).ennreal_toReal.log
  have hD1m : Measurable D1 := (measurable_disk η hwn hε hv.le hT0 _).ennreal_toReal.log
  have hA := hA1 T
  have hlT := hgC T (by linarith)
  have hAg := hgA T (by linarith)
  have hClA : Cl p * A T ≤ (cd + Cu p * CG + Cl p + |Real.log (d ^ 2)| + CG) * A T := by
    have := hCu0 p
    gcongr
    have : 0 ≤ cd := abs_nonneg _
    nlinarith [abs_nonneg (Real.log (d ^ 2))]
  refine ⟨?_, hlow.trans (ENNReal.ofReal_le_ofReal hClA), hlow⟩
  -- the two-sided bound
  have hlogdT : Real.log (d ^ 2 * T) ≤ (|Real.log (d ^ 2)| + CG) * A T := by
    rw [Real.log_mul (by positivity) hT0.ne']
    have : |Real.log (d ^ 2)| ≤ |Real.log (d ^ 2)| * A T := le_mul_of_one_le_right (abs_nonneg _) hA
    nlinarith [le_abs_self (Real.log (d ^ 2))]
  have hpt : ∀ᵐ ω ∂P, ‖D ω - γ * T‖ ≤
      max (D ω - γ * T) 0 + (max (γ * T - D1 ω) 0 + Real.log (d ^ 2 * T)) := by
    filter_upwards [diskLog_ge η hwn hε hv.le hd hT0 h1] with ω hω
    rw [Real.norm_eq_abs]
    have hl0 : 0 ≤ Real.log (d ^ 2 * T) := Real.log_nonneg hdT
    rcases le_total 0 (D ω - γ * T) with h | h
    · rw [abs_of_nonneg h]
      have := le_max_left (D ω - γ * T) 0
      have := le_max_right (γ * T - D1 ω) 0
      linarith
    · rw [abs_of_nonpos h]
      have := le_max_right (D ω - γ * T) 0
      have := le_max_left (γ * T - D1 ω) 0
      linarith
  have hconst : eLpNorm (fun _ : Ω => Real.log (d ^ 2 * T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (Real.log (d ^ 2 * T)) := by
    rw [eLpNorm_const _ (by simpa using (by linarith : (0 : ℝ) < p))
      (IsProbabilityMeasure.ne_zero P), measure_univ, ENNReal.one_rpow, mul_one]
    exact le_of_eq (Real.enorm_eq_ofReal (Real.log_nonneg hdT))
  have hfun : (fun ω => max (D ω - γ * T) 0 + (max (γ * T - D1 ω) 0 + Real.log (d ^ 2 * T))) =
      (fun ω => max (D ω - γ * T) 0) + ((fun ω => max (γ * T - D1 ω) 0) +
        fun _ => Real.log (d ^ 2 * T)) := rfl
  refine (eLpNorm_mono_ae_real (hDm.sub_const _).aestronglyMeasurable hpt).trans ?_
  rw [hfun]
  refine (eLpNorm_add_le hp1).trans ((add_le_add hup ((eLpNorm_add_le hp1).trans
    (add_le_add hlow hconst))).trans ?_)
  have n1 : 0 ≤ Cl p * A T := by have := hCl0 p; positivity
  have n2 : 0 ≤ Real.log (d ^ 2 * T) := Real.log_nonneg hdT
  have n3 : 0 ≤ cd + Cu p * A (T + 2) := by
    have := hCu0 p
    have := hA1 (T + 2)
    have : 0 ≤ cd := abs_nonneg _
    positivity
  rw [← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add n3 (add_nonneg n1 n2)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hCuA : Cu p * A (T + 2) ≤ Cu p * CG * A T := by
    have := mul_le_mul_of_nonneg_left hAg (hCu0 p).le
    linarith
  have hcdA : cd ≤ cd * A T := le_mul_of_one_le_right (abs_nonneg _) hA
  nlinarith

end KPZ.SHF.DiskMassProof
