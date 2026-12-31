module

import KPZ.Proofs.Sec11.Kernels.Scale
public import KPZ.Proofs.Sec11.Units.Scale
public import KPZ.Statements.Sec10.Boxes
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Closed.ConcavityTailsPartHeight
import KPZ.Proofs.Closed.MeanAndHighValues
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Uniform exponential moments for the origin heights, centered at the planar linear drift.
For the torus, the box estimate controls both the mean displacement and the fluctuation scale. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Units

theorem lintegral_rpow_le_of_eLpNorm_le {Ω E : Type} [MeasurableSpace Ω]
    [TopologicalSpace E] [ENorm E] {P : Measure Ω} {X : Ω → E}
    {p a : ℝ} (hp : 0 < p) (hX : AEStronglyMeasurable X P)
    (h : eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal a) :
    (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ (ENNReal.ofReal a) ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hX, ENNReal.toReal_ofReal hp.le] at h
  have hh := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hh

private theorem estimates_of_eLpNorm_two {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : MemLp X 2 P) {a : ℝ} (ha : 0 ≤ a)
    (h : eLpNorm X 2 P ≤ ENNReal.ofReal a) :
    |∫ ω, X ω ∂P| ≤ a ∧ Real.sqrt (variance X P) ≤ a := by
  constructor
  · have hh := (enorm_integral_le_lintegral_enorm (μ := P) (f := X)).trans
      ((lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans h)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff ha] at hh
  · have hh := lintegral_rpow_le_of_eLpNorm_le (p := 2) (by norm_num) hX.aestronglyMeasurable
      (by simpa only [ENNReal.ofReal_ofNat] using h)
    have he (x : ℝ) : ‖x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (x ^ (2 : ℕ)) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) (by norm_num),
        Real.rpow_two, sq_abs]
    simp_rw [he] at hh
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.rpow_two,
      ← ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq
        hX.aestronglyMeasurable).1 hX) (ae_of_all _ fun _ => sq_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hh
    exact (Real.sqrt_le_sqrt ((variance_le_expectation_sq hX.aestronglyMeasurable).trans hh)).trans_eq
      (Real.sqrt_sq ha)

private theorem exp_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → ℝ} (hF : Measurable F) {m b A D c C : ℝ}
    (hA : 0 < A) (hc : 0 < c) (hb : |m - b| ≤ D * A)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |F ω - m| / A)) ∂P ≤ ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |(F ω - b) / A|)) ∂P) ≤
      ENNReal.ofReal (Real.exp (c * D) * C) := by
  have hm : Measurable fun ω => ENNReal.ofReal (Real.exp (c * |F ω - m| / A)) := by
    fun_prop
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (c * D)) *
          ENNReal.ofReal (Real.exp (c * |F ω - m| / A)) ∂P := by
      refine lintegral_mono fun ω => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [abs_div, abs_of_pos hA, ← mul_div_assoc]
      have hh := (show |F ω - b| ≤ |F ω - m| + |m - b| by
        simpa only [sub_add_sub_cancel] using abs_add_le (F ω - m) (m - b))
      apply (div_le_iff₀ hA).mpr
      rw [add_mul, div_mul_cancel₀ _ hA.ne']
      linarith only [mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hb _)) hc.le]
    _ ≤ _ := by
      rw [lintegral_const_mul _ hm, ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_right h _

theorem originBox {η : Mollifier} {Cw : ℝ} (hbox : PeriodicBoxBounds.Stmt) (hw : 1 ≤ Cw) :
    ∃ K D : ℝ, 1 ≤ K ∧ 0 < D ∧
    ∀ (B : KernelScale Cw) (t : ℝ), 2 ≤ t →
      K * growthRadius η B.d B.v B.Pp B.ξp t ≤ B.side.toReal →
      |(∫ ω, twoEndedHeight η B.d B.v B.ξ 0 t 0 0 ω ∂B.P) -
          velocity η B.d B.v B.Pp B.ξp * t| ≤ D * B.size η t ∧
      twoEndedGrowthSize η B.d B.v B.P B.ξ t ≤ (1 + D) * B.size η t := by
  obtain ⟨K, hK, hh⟩ := hbox η Cw hw
  obtain ⟨D, hD, hD'⟩ := hh 1 2 zero_lt_one (by norm_num)
  refine ⟨K, D, hK, hD, ?_⟩
  intro B t ht hside
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  let F := twoEndedHeight η B.d B.v B.ξ 0 t 0 0
  let γ := velocity η B.d B.v B.Pp B.ξp
  have hF : MemLp F 2 B.P :=
    Foundations.twoEndedIntegrable η B.d B.v B.side B.window.d_pos B.window.v_pos.le
      (KernelEstimates.cutoff_le_side B) B.Ω B.P B.ξ B.white.toIsWhiteNoise 0 t ht'
      0 0 2 ENNReal.ofNat_ne_top
  let X := fun ω => F ω - γ * t
  have hX : MemLp X 2 B.P := hF.sub (memLp_const _)
  have he := hD' B.side B.side_ge B.side_lt B.Ωp B.Pp B.ξp B.whiteP B.Ω B.P B.ξ B.white
    B.d B.v B.window 0 t ht hside
  rw [ENNReal.ofReal_ofNat] at he
  have hnorm : eLpNorm X 2 B.P ≤ ENNReal.ofReal (D * B.size η t) :=
    (eLpNorm_mono_enorm hX.aestronglyMeasurable fun ω => by
      rw [Real.enorm_eq_ofReal_abs]
      refine le_iSup_of_le (0 : Plane) (le_iSup_of_le (0 : Plane) ?_)
      simp only [norm_zero, add_zero, Real.one_rpow, div_one, smul_zero, zero_add]
      rfl).trans he.2
  obtain ⟨hm, hs⟩ := estimates_of_eLpNorm_two hX (by positivity [size_pos (η := η) B t]) hnorm
  change |∫ ω, F ω - γ * t ∂B.P| ≤ _ at hm
  rw [integral_sub (hF.integrable one_le_two) (integrable_const _), integral_const,
    probReal_univ, one_smul] at hm
  change Real.sqrt (variance (fun ω => F ω - γ * t) B.P) ≤ _ at hs
  rw [variance_sub_const hF.aestronglyMeasurable] at hs
  refine ⟨hm, ?_⟩
  change 1 + Real.sqrt (variance F B.P) ≤ _
  rw [add_mul, one_mul]
  exact add_le_add (size_one_le B t) hs

theorem origin_exponential {η : Mollifier} {Cw : ℝ} (hbox : PeriodicBoxBounds.Stmt) (hw : 1 ≤ Cw) :
    ∃ K D c C : ℝ, 1 ≤ K ∧ 1 ≤ D ∧ 0 < c ∧ 0 < C ∧
    ∀ (B : KernelScale Cw) (t : ℝ), 2 ≤ t →
      K * growthRadius η B.d B.v B.Pp B.ξp t ≤ B.side.toReal →
      let γ := velocity η B.d B.v B.Pp B.ξp
      let A := B.size η t
      twoEndedGrowthSize η B.d B.v B.P B.ξ t ≤ D * A ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |(twoEndedHeight η B.d B.v B.ξ 0 t 0 0 ω - γ * t) / A|))
        ∂B.P) ≤ ENNReal.ofReal C ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (c * |(twoEndedHeight η B.d B.v B.ξp 0 t 0 0 ω - γ * t) / A|))
        ∂B.Pp) ≤ ENNReal.ofReal C := by
  obtain ⟨K, D, hK, hD, hbox'⟩ := originBox hbox hw (η := η)
  obtain ⟨D', T₀, hD', hmean⟩ := meanAndHighValues η Cw hw
  obtain ⟨C, c, hC, hc, htail⟩ := concavityTails_partHeight
  let c' := c / (1 + D)
  have hc' : 0 < c' := by dsimp [c']; positivity
  have hc'c : c' ≤ c := div_le_self hc.le (by linarith)
  refine ⟨K, 1 + D, c', Real.exp (c' * max D D') * C, hK, by linarith, hc', by positivity, ?_⟩
  intro B t ht hside
  let A := B.size η t
  let A' := twoEndedGrowthSize η B.d B.v B.P B.ξ t
  let γ := velocity η B.d B.v B.Pp B.ξp
  have ht' : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have hA := size_pos (η := η) B t
  have hA' : 0 < A' := zero_lt_one.trans_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨hm, hscale⟩ := hbox' B t ht hside
  have hp := (hmean B.Ωp B.Pp B.ξp B.whiteP B.d B.v B.window t ht).1
  change |γ * t - ∫ ω, twoEndedHeight η B.d B.v B.ξp 0 t 0 0 ω ∂B.Pp| ≤ D' * A at hp
  rw [abs_sub_comm] at hp
  have hdo {a : ℝ} (ha : 0 ≤ a) : c' * a / A ≤ c * a / A' := by
    apply (div_le_div_iff₀ hA hA').mpr
    calc
      c' * a * A' ≤ c' * a * ((1 + D) * A) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = c * a * A := by
        dsimp [c']
        field_simp
  have hd := B.window.d_pos
  have hv := B.window.v_pos
  have hdl := KernelEstimates.cutoff_le_side B
  have hFl := (Foundations.twoEndedConvex η B.d B.v B.side hd hv.le hdl B.Ω B.P B.ξ
    B.white.toIsWhiteNoise 0 t ht').2.1 0 0
  have hFp := (Foundations.twoEndedConvex η B.d B.v ⊤ hd hv.le le_top B.Ωp B.Pp B.ξp
    B.whiteP.toIsWhiteNoise 0 t ht').2.1 0 0
  refine ⟨hscale, exp_shift hFl hA hc' (hm.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hA.le)) ?_,
    exp_shift hFp hA hc' (hp.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le)) ?_⟩
  · refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hdo (abs_nonneg _)))).trans ?_
    simpa only [sub_zero] using
      (htail η B.d B.v B.side hd hv hdl B.Ω B.P B.ξ B.white 0 t ht' 0 0).2.1
  · refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc'c (abs_nonneg _)) hA.le))).trans ?_
    simpa only [sub_zero, KernelScale.size] using
      (htail η B.d B.v ⊤ hd hv le_top B.Ωp B.Pp B.ξp B.whiteP 0 t ht' 0 0).2.1

end KPZ.Units
