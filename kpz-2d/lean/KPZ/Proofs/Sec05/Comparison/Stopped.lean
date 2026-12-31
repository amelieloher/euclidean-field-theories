module

public import KPZ.Proofs.Sec05.Comparison.Measure
import KPZ.Proofs.Sec05.Energy.Stationary
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import KPZ.Proofs.Common.Lattice

/-!
# The stopped estimate for a single localized test

This integrates the signed assertion of Lemma 5.8 and applies the square
estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

variable {Ω : Type} [MeasurableSpace Ω]

/-- Energy integrated up to the evaluation time, at smoothing times decreasing
from the starting time to the endpoint smoothing time. -/
@[expose] public noncomputable def integratedEnergy (η : Mollifier) (d v : ℝ)
    {l : ℝ≥0∞} (ξ : NoiseSpace l → Ω → ℝ) (s T : ℝ) (h : Height) (ω : Ω) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    let A := maximiser (s + T - t) (flow η d v ξ 0 t h ω) 0
    pairing η d v l A A

private theorem periodic_multiplierChange {η : Mollifier} {d v D : ℝ} {l : ℝ≥0∞}
    {n : ℕ} {g : (Fin (n + 2) → Plane) → ℝ} (hg : IsPeriodicTest l g) :
    IsPeriodicTest l (multiplierChange η d v l D g) := by
  intro β hβ X
  simp only [multiplierChange, hg β hβ X, Pi.add_apply, add_sub_add_comm, torusPotential,
    WeightAux.periodize_add_lattice l _ _ (KPZ.sub_mem_lattice (hβ 0) (hβ 1))]

private theorem sqrt_average_le {P : Measure Height} [IsProbabilityMeasure P]
    {Q : Height → ℝ} (hQ : Integrable Q P) (hQ₀ : 0 ≤ᵐ[P] Q) {L : ℝ}
    (hL : 0 < L) (hQ₁ : ∫ h, Q h ∂P ≤ L) :
    (∫⁻ h, ENNReal.ofReal (2 * Real.sqrt (Q h)) ∂P) ≤
      ENNReal.ofReal (2 * Real.sqrt L) := by
  let b := Real.sqrt L
  have hb : 0 < b := Real.sqrt_pos.2 hL
  have hB := (hQ.div_const b).add (integrable_const b)
  calc
    _ ≤ ∫⁻ h, ENNReal.ofReal (Q h / b + b) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hQ₀] with h hh
      apply ENNReal.ofReal_le_ofReal
      have hsq := sq_nonneg (Real.sqrt (Q h) - b)
      rw [sub_sq, Real.sq_sqrt hh] at hsq
      have he : (Q h / b + b) * b = Q h + b ^ 2 := by field_simp
      apply (le_of_mul_le_mul_right _ hb)
      rw [he]
      nlinarith only [hsq]
    _ = ENNReal.ofReal ((∫ h, Q h ∂P) / b + b) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun h => Q h / b + b) hB]
      · rw [integral_add (hQ.div_const _) (integrable_const _), integral_div, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      · filter_upwards [hQ₀] with h hh
        exact add_nonneg (div_nonneg hh hb.le) hb.le
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : L / b = b := (div_eq_iff hb.ne').2 (Real.sq_sqrt hL.le |>.symm.trans (pow_two b))
      linarith only [div_le_div_of_nonneg_right hQ₁ hb.le, he]

public theorem incoming_moment {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞} {μ : Measure Height}
    (hl : 0 < l) {r S B : ℝ} (hr : 0 < r)
    (h : eLpNorm (fun h : Height => pairDensity η l r (maximiser S h 0)) 1 μ ≤
      ENNReal.ofReal (B * gammaFactor η d v r)) :
    (∫⁻ h, ENNReal.ofReal (pairDensity η l r (maximiser S h 0)) ∂μ) ≤
      ENNReal.ofReal (B * gammaFactor η d v r) := by
  have hm : Measurable (fun h : Height => pairDensity η l r (maximiser S h 0)) := by
    have H := (Energy.measurable_pairDensity_maximiser η hl hr).comp
      (show Measurable (fun h : Height => (S, h)) from measurable_const.prodMk measurable_id)
    simpa only [Function.comp_def] using H
  rw [eLpNorm_one_eq_lintegral_enorm hm.aestronglyMeasurable] at h
  convert h using 1
  apply lintegral_congr
  intro x
  exact (Real.enorm_eq_ofReal (Energy.pairDensity_nonneg η r l _)).symm

/-- Average the stopped signed estimate for one bounded periodic test. -/
public theorem stopped_test_average (hS : StoppedEnergy.Stmt)
    {η : Mollifier} {d v D s T L : ℝ} {l : ℝ≥0∞} {n : ℕ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hD : 0 < D) (hs : 0 < s) (hT : 0 < T) (hL : 0 < L)
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    (g : (Fin (n + 2) → Plane) → ℝ) (hgm : Measurable g) (hgp : IsPeriodicTest l g)
    (hg : ∀ X, |g X| ≤ 1) :
    let φ := multiplierChange η d v l D g
    let Q := fun h : Height => ∫ Z, attractedTransfer η d v l s (s + T) (tensorSquare φ) Z
      ∂Measure.pi fun _ => maximiser (s + T) h 0
    Integrable Q μ → (∫ h, Q h ∂μ) ≤ L →
      (∫⁻ h : Height, ∫⁻ ω in
        {ω | integratedEnergy η d v ξ s T h ω < 1 / ((2 * (n + 2) : ℕ) * ((2 * (n + 2) : ℕ) + 1) : ℝ)},
        ENNReal.ofReal |∫ X, φ X ∂Measure.pi fun _ => maximiser s (flow η d v ξ 0 T h ω) 0|
        ∂P ∂μ) ≤ ENNReal.ofReal (2 * Real.sqrt L) := by
  intro φ Q hQ hQL
  let _ : IsProbabilityMeasure μ := hμ.1
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hW := (continuous_weight (v := v) η hd hD hl hlt).measurable
  have hφ : Measurable φ := hgm.mul
    (hW.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  obtain ⟨B,hB⟩ := bounded_weight (v := v) η hd hv hD hl hlt hdl
  have hφb : ∃ B, ∀ X, |φ X| ≤ B := by
    refine ⟨B, fun X => ?_⟩
    change |g X * weight η d v D l (X 0 - X 1)| ≤ B
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg X)).trans (hB _)
  have he (h : Height) (hh : IsPeriodic l h) :=
    (hS η d v l hd hv hdl hlt Ω P ξ hξ h hh s T hs hT).2 (n + 2) (by omega)
      φ hφ hφb (periodic_multiplierChange hgp)
  apply le_trans _ (sqrt_average_le hQ (hμ.2.1.mono fun h hh => (he h hh.1).1) hL hQL)
  apply lintegral_mono_ae
  filter_upwards [hμ.2.1] with h hh
  simpa only [integratedEnergy, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    (he h hh.1).2

end KPZ.Comparison
