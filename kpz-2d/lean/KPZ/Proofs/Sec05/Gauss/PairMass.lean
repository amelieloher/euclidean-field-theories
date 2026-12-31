module

public import KPZ.Proofs.Sec05.Gauss.Lattice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import KPZ.Proofs.Sec08.Resolvent.HeatPeriodization
import KPZ.Proofs.Sec06.Contraction.Heat
import KPZ.Proofs.Common.Lattice

/-!
The leading Gaussian factor in Step 4. Symmetrizing the radial source
cancels the linear displacement term before the lattice sum.
-/

open Filter MeasureTheory Metric
open scoped ENNReal

namespace KPZ

private theorem gauss_heat_kernel_symmetric (x w : Plane) (hw : ‖w‖ ≤ 1) :
    (heatKernel 2 (x + w) + heatKernel 2 (x - w)) / 2 ≤
      heatKernel 2 x + 8 * ‖w‖ ^ 2 * heatKernel 8 x := by
  have H := mul_le_mul_of_nonneg_left (gauss_heat_symmetric_remainder x w hw)
    (inv_nonneg.mpr (by positivity : 0 ≤ 4 * Real.pi))
  unfold heatKernel
  convert H using 1 <;> (field_simp [Real.pi_ne_zero]; ring_nf)

private theorem gauss_periodized_heat_nonneg (l : ℝ≥0∞) {s : ℝ} (hs : 0 < s) (x : Plane) :
    0 ≤ periodize l (heatKernel s) x := by
  apply tsum_nonneg
  intro β
  unfold heatKernel
  positivity

/-- Uniform second-order upper remainder for the symmetrized periodized Gaussian. -/
public theorem gauss_periodized_heat_symmetric :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → ∀ x w : Plane, ‖w‖ ≤ 1 →
      (periodize l (heatKernel 2) (x + w) + periodize l (heatKernel 2) (x - w)) / 2 ≤
        periodize l (heatKernel 2) x + C * ‖w‖ ^ 2 := by
  obtain ⟨C, hC, h₈⟩ := gauss_periodized_heat_bound (by norm_num : (0 : ℝ) < 8)
  obtain ⟨_, _, h₂⟩ := gauss_periodized_heat_bound (by norm_num : (0 : ℝ) < 2)
  refine ⟨8 * C, by positivity, ?_⟩
  intro l hl x w hw
  let _ : Countable (lattice l) := KPZ.countable_lattice l
  have hplus := (h₂ l hl (x + w)).1
  have hminus := (h₂ l hl (x - w)).1
  have h₀ := (h₂ l hl x).1
  have h₈x := h₈ l hl x
  have he (β : lattice l) :
      (heatKernel 2 (x + w - β) + heatKernel 2 (x - w - β)) / 2 ≤
        heatKernel 2 (x - β) + (8 * ‖w‖ ^ 2) * heatKernel 8 (x - β) := by
    rw [show x + w - (β : Plane) = x - β + w by abel,
      show x - w - (β : Plane) = x - β - w by abel]
    exact gauss_heat_kernel_symmetric _ _ hw
  have hsum := ((hplus.add hminus).div_const 2).tsum_le_tsum he
    (h₀.add (h₈x.1.mul_left (8 * ‖w‖ ^ 2)))
  rw [tsum_div_const, hplus.tsum_add hminus, h₀.tsum_add (h₈x.1.mul_left (8 * ‖w‖ ^ 2)),
    tsum_mul_left] at hsum
  exact hsum.trans (add_le_add_right ((mul_le_mul_of_nonneg_left h₈x.2
    (by positivity : 0 ≤ 8 * ‖w‖ ^ 2)).trans_eq (by ring)) _)

/-- The heat average of a periodized even source has the sharp leading value at
its center, with an error bounded by the mass times the square of its radius. -/
public theorem gauss_periodized_source_mass :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l → ∀ (a : Plane) {h : ℝ},
      0 ≤ h → h ≤ 1 → ∀ {F : Plane → ℝ≥0∞}, Measurable F →
      (∀ z, F (-z) = F z) → (∀ z, h < ‖z‖ → F z = 0) →
      (∫⁻ y, ∑' β : lattice l, F (a + y - β)
        ∂volume.withDensity (fun y => ENNReal.ofReal (heatKernel 2 y))) ≤
        ENNReal.ofReal (periodize l (heatKernel 2) (-a) + C * h ^ 2) * (∫⁻ w, F w) := by
  obtain ⟨C, hC, hsym⟩ := gauss_periodized_heat_symmetric
  refine ⟨C, hC, ?_⟩
  intro l hl a h hh hh₁ F hF heven hsupp
  rw [gauss_lintegral_periodized (by norm_num : (0 : ℝ) < 2) hl a hF]
  let P := periodize l (heatKernel 2)
  let A (w : Plane) := ENNReal.ofReal (P (w - a)) * F w
  let B (w : Plane) := ENNReal.ofReal (P (-w - a)) * F w
  have hPm : Measurable P := KPZ.Contraction.periodicHeat_measurable l 2
  have hPP (w : Plane) : 0 ≤ P w := gauss_periodized_heat_nonneg l (by norm_num) _
  have hAm : Measurable A :=
    (ENNReal.measurable_ofReal.comp (hPm.comp (measurable_id.sub_const a))).mul hF
  have hBm : Measurable B :=
    (ENNReal.measurable_ofReal.comp (hPm.comp (measurable_neg.sub_const a))).mul hF
  have hAB : (∫⁻ w, A w) = ∫⁻ w, B w := by
    let e := LinearIsometryEquiv.neg ℝ (E := Plane)
    have hmp : MeasurePreserving e volume volume := e.measurePreserving
    have H := hmp.lintegral_comp hAm
    have he : A ∘ e = B := by
      funext w
      change ENNReal.ofReal (P (-w - a)) * F (-w) = _
      change _ = ENNReal.ofReal (P (-w - a)) * F w
      rw [heven]
    exact H.symm.trans (congrArg (fun f => ∫⁻ w, f w) he)
  have he : (∫⁻ w, A w) = (∫⁻ w, (A w + B w) / 2) := by
    simp_rw [ENNReal.div_eq_inv_mul]
    have hm : Measurable (fun w => A w + B w) := hAm.add hBm
    rw [lintegral_const_mul _ hm, lintegral_add_left hAm, ← hAB]
    simpa only [two_mul] using (ENNReal.inv_mul_cancel_left (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).symm
  change (∫⁻ w, A w) ≤ _
  rw [he, ← lintegral_const_mul _ hF]
  apply lintegral_mono
  intro w
  change (A w + B w) / 2 ≤ ENNReal.ofReal (P (-a) + C * h ^ 2) * F w
  by_cases hw : h < ‖w‖
  · simp only [A, B, hsupp w hw, mul_zero, add_zero, ENNReal.zero_div, le_rfl]
  · have hn := le_of_not_gt hw
    have h₀ := hsym hl (-a) w (hn.trans hh₁)
    have hb : (P (w - a) + P (-w - a)) / 2 ≤ P (-a) + C * h ^ 2 := by
      change (P ((-a) + w) + P ((-a) - w)) / 2 ≤ _ at h₀
      rw [show -a + w = w - a by abel, show -a - w = -w - a by abel] at h₀
      exact h₀.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hn 2) hC) _)
    have hhalf : ENNReal.ofReal ((P (w - a) + P (-w - a)) / 2) =
        (ENNReal.ofReal (P (w - a)) + ENNReal.ofReal (P (-w - a))) / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add (hPP _) (hPP _)]
      norm_num
    unfold A B
    rw [← add_mul, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← hhalf]
    gcongr

end KPZ
