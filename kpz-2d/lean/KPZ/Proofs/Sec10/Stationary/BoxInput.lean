module

public import KPZ.Proofs.Sec10.Stationary.Observables
public import KPZ.Statements.Sec10.Boxes
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Conversion of the periodic box bound to the perturbation used in
Step 2 of the proof of Proposition 10.4. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace KPZ.StationaryProof

public theorem box_to_normalized {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ≥0∞} {A p C : ℝ} (hA : 0 < A) (hp : 0 < p) (hC : 0 ≤ C)
    (hF : MemLp F (ENNReal.ofReal p) P)
    (h : eLpNorm F (ENNReal.ofReal p) P ≤ ENNReal.ofReal (A * C)) :
    MemLp (fun ω => (F ω).toReal / A) (ENNReal.ofReal p) P ∧
      lpNorm (fun ω => (F ω).toReal / A) (ENNReal.ofReal p) P ≤ C ∧
      (∀ᵐ ω ∂P, F ω ≠ ⊤) := by
  have hp₀ := (ENNReal.ofReal_pos.2 hp).ne'
  have hI := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp₀ ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable).1 hF.eLpNorm_lt_top
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le] at hI
  have hm : AEMeasurable (fun ω => F ω ^ p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hF.aemeasurable
  have hfin : ∀ᵐ ω ∂P, F ω ≠ ⊤ := by
    filter_upwards [ae_lt_top' hm hI.ne] with ω hω htop
    rw [htop, ENNReal.top_rpow_of_pos hp] at hω
    exact (lt_irrefl _) hω
  have he := ofReal_toReal_profile hfin (ENNReal.ofReal p)
  have hR : MemLp (fun ω => (F ω).toReal) (ENNReal.ofReal p) P := by rw [memLp_iff, ← he]; exact hF.eLpNorm_lt_top
  have hreal : lpNorm (fun ω => (F ω).toReal) (ENNReal.ofReal p) P ≤ A * C := by
    rw [← toReal_eLpNorm, ← he, ← ENNReal.toReal_ofReal (mul_nonneg hA.le hC)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have heq : (fun ω => (F ω).toReal / A) = A⁻¹ • (fun ω => (F ω).toReal) := by
    funext ω
    simp [div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ⟨hR.const_smul _, ?_, hfin⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (inv_nonneg.mpr hA.le), ← div_eq_inv_mul, div_le_iff₀ hA, mul_comm C A]
  exact hreal

/-- The box supremum as a dimensionless random variable. -/
@[expose] public def stationaryTheta {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (t r γ A : ℝ) (ω : Ω) : ℝ :=
  (⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η d v ξ 1 (1 + t) (r • x) (r • y) ω - γ * t| /
      (1 + ‖x‖ + ‖y‖) ^ (1 / 10 : ℝ))).toReal / A

public theorem stationaryTheta_nonneg {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace l → Ω → ℝ) (t r γ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) (ω : Ω) : 0 ≤ stationaryTheta η d v ξ t r γ A ω :=
  div_nonneg ENNReal.toReal_nonneg hA

public theorem stationaryTheta_from_box {η : Mollifier} {Cw : ℝ} (hw₁ : 1 ≤ Cw)
    (hbox : PeriodicBoxBounds.Stmt) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧
    ∀ {l : ℝ≥0∞}, 8 ≤ l → l < ⊤ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace ⊤ → Ω → ℝ}, IsRegularWhiteNoise ⊤ ξ P →
    ∀ {Ωl : Type} [MeasurableSpace Ωl] {Pl : Measure Ωl} [IsProbabilityMeasure Pl]
      {ξl : NoiseSpace l → Ωl → ℝ}, IsRegularWhiteNoise l ξl Pl →
    ∀ {d v : ℝ}, TwoSidedWindow Cw d v →
    ∀ {t : ℝ}, 2 ≤ t → K * growthRadius η d v P ξ t ≤ l.toReal →
    let r := growthRadius η d v P ξ t
    let A := twoEndedGrowthSize η d v P ξ t
    let γ := velocity η d v P ξ
    let Θ := stationaryTheta η d v ξl t r γ A
    MemLp Θ (ENNReal.ofReal p) Pl ∧ lpNorm Θ (ENNReal.ofReal p) Pl ≤ C ∧
      ∀ᵐ ω ∂Pl, ∀ x y : Plane,
      |twoEndedHeight η d v ξl 1 (t + 1) x y ω - γ * t| ≤ A * Θ ω *
        (1 + (‖x‖ + ‖y‖) / r) ^ (1 / 10 : ℝ) := by
  obtain ⟨K, hK, h⟩ := hbox η Cw hw₁
  refine ⟨K, hK, ?_⟩
  intro p hp
  obtain ⟨C, hC, hb⟩ := h (1 / 10) p (by norm_num) hp
  refine ⟨C, hC, ?_⟩
  intro l hl₈ hlt Ω _ P _ ξ hξ Ωl _ Pl _ ξl hξl d v hw t ht hside
  let r := growthRadius η d v P ξ t
  let A := twoEndedGrowthSize η d v P ξ t
  let γ := velocity η d v P ξ
  let Θ := stationaryTheta η d v ξl t r γ A
  let F (ω : Ωl) := ⨆ x : Plane, ⨆ y : Plane, ENNReal.ofReal
    (|twoEndedHeight η d v ξl 1 (1 + t) (r • x) (r • y) ω - γ * t| /
      (1 + ‖x‖ + ‖y‖) ^ (1 / 10 : ℝ))
  have hA : 0 < A := zero_lt_one.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (by linarith) hA)
  obtain ⟨hF, hFn⟩ := hb l hl₈ hlt Ω P ξ hξ Ωl Pl ξl hξl d v hw 1 t ht hside
  change MemLp F (ENNReal.ofReal p) Pl at hF
  change eLpNorm F (ENNReal.ofReal p) Pl ≤ ENNReal.ofReal (C * A) at hFn
  rw [mul_comm C] at hFn
  obtain ⟨hΘ, hΘn, hfin⟩ := box_to_normalized hA (zero_lt_one.trans_le hp) hC.le hF hFn
  refine ⟨hΘ, hΘn, ?_⟩
  filter_upwards [hfin] with ω hω
  intro x y
  let x' := r⁻¹ • x
  let y' := r⁻¹ • y
  have hx : r • x' = x := by dsimp [x']; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hy : r • y' = y := by dsimp [y']; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hn (z : Plane) : ‖r⁻¹ • z‖ = ‖z‖ / r := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
  have hp₀ : 0 < (1 + ‖x'‖ + ‖y'‖) ^ (1 / 10 : ℝ) := by positivity
  have hh : ENNReal.ofReal
      (|twoEndedHeight η d v ξl 1 (1 + t) (r • x') (r • y') ω - γ * t| /
        (1 + ‖x'‖ + ‖y'‖) ^ (1 / 10 : ℝ)) ≤ F ω :=
    (le_iSup (fun y : Plane => ENNReal.ofReal
      (|twoEndedHeight η d v ξl 1 (1 + t) (r • x') (r • y) ω - γ * t| /
        (1 + ‖x'‖ + ‖y‖) ^ (1 / 10 : ℝ))) y').trans
      (le_iSup (fun x : Plane => ⨆ y : Plane, ENNReal.ofReal
        (|twoEndedHeight η d v ξl 1 (1 + t) (r • x) (r • y) ω - γ * t| /
          (1 + ‖x‖ + ‖y‖) ^ (1 / 10 : ℝ))) x')
  have hreal := ENNReal.toReal_mono hω hh
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hp₀.le)] at hreal
  have hu := (div_le_iff₀ hp₀).1 hreal
  rw [hx, hy, show (1 + ‖x'‖ + ‖y'‖) = 1 + (‖x‖ + ‖y‖) / r by
    simp only [x', y', hn, add_div, add_assoc], add_comm (1 : ℝ) t] at hu
  change _ ≤ A * Θ ω * _
  simpa only [Θ, stationaryTheta, mul_comm A, div_mul_cancel₀ _ hA.ne'] using hu

end KPZ.StationaryProof
