module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Laplace
public import SigmaModel.Proofs.Drift.TorusIntegrals.Taylor
public import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceTwo

/-!
# Second-order scaled integral for `DriftTorusIntegrals`

The normalized parameter compactifies the Taylor bounds needed by the port of
the Laplace estimate at L2458–L2463.
-/

public section

open MeasureTheory Filter Asymptotics Set
open scoped Topology

namespace SigmaModel.DriftTorus

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def laplaceScale (u : E) : ℝ := 1 + ‖u‖

omit [NormedSpace ℝ E] in
theorem laplaceScale_one_le (u : E) : 1 ≤ laplaceScale u := by
  unfold laplaceScale
  exact le_add_of_nonneg_right (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem laplaceScale_pos (u : E) : 0 < laplaceScale u :=
  one_pos.trans_le (laplaceScale_one_le u)

@[expose] def laplaceBase (u : E) : E × ℝ :=
  ((laplaceScale u)⁻¹ • u, ((laplaceScale u) ^ 2)⁻¹)

private theorem laplaceBase_mem (u : E) :
    laplaceBase u ∈ Metric.closedBall (0 : E) 1 ×ˢ Set.Icc 0 1 := by
  have h := laplaceScale_pos u
  constructor
  · change (laplaceScale u)⁻¹ • u ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul, div_le_one h]
    exact le_add_of_nonneg_left zero_le_one
  · exact ⟨by unfold laplaceBase; positivity,
      inv_le_one_of_one_le₀ (one_le_pow₀ (laplaceScale_one_le u))⟩

private theorem continuous_laplaceBase : Continuous (laplaceBase (E := E)) := by
  have h : Continuous (laplaceScale (E := E)) := continuous_const.add continuous_norm
  exact (h.inv₀ (fun u => (laplaceScale_pos u).ne')).smul continuous_id |>.prodMk
    ((h.pow 2).inv₀ fun u => pow_ne_zero _ (laplaceScale_pos u).ne')

@[expose] def scaledExponent (F : (E × ℝ) × ℝ → ℝ) (t : ℝ) (u : E) : ℝ :=
  laplaceScale u ^ 2 * F (laplaceBase u, t * laplaceScale u ^ 2)

theorem scaled_integral_expansion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (F : (E × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ 3 F)
    (χ : ℝ → E → ℝ) {r t₀ c δ : ℝ}
    (hr : 0 < r) (ht₀ : 0 < t₀) (hc : 0 < c) (hδ : 0 < δ)
    (hH : ∀ u, c * ‖u‖ ^ 2 ≤ -scaledExponent F 0 u)
    (hχ : ∀ t u, 0 < t → t < t₀ →
      0 ≤ χ t u ∧ χ t u ≤ 1 ∧ (t * ‖u‖ ^ 2 ≤ r ^ 2 → χ t u = 1))
    (hm : ∀ t, 0 < t → t < t₀ → Measurable (χ t))
    (hs : ∀ t u, 0 < t → t < t₀ → χ t u ≠ 0 →
      t * laplaceScale u ^ 2 ≤ δ ∧ scaledExponent F t u ≤ -(c * ‖u‖ ^ 2)) :
    ∃ z a b : ℝ, 0 < z ∧
      (fun t => (∫ u, χ t u * Real.exp (scaledExponent F t u) ∂μ) -
        (z + t*a + t^2*b)) =O[𝓝[>] 0] (fun t => t^3) := by
  let P := Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (0 : ℝ) 1
  obtain ⟨C, hC, htaylor⟩ := taylor_parameter hF ((isCompact_closedBall _ _).prod isCompact_Icc)
    hδ (S := P)
  let H := fun u => -scaledExponent F 0 u
  let J (j : ℕ) (u : E) := iteratedDeriv j (fun w => F (laplaceBase u,w)) 0
  let X₁ (u : E) := laplaceScale u ^ 4 * J 1 u
  let X₂ (u : E) := laplaceScale u ^ 6 * (J 2 u / 2)
  let ρ (t : ℝ) (u : E) :=
    (scaledExponent F t u + H u - t * X₁ u - t^2 * X₂ u) / t^3
  have hscale : Continuous (laplaceScale (E := E)) := continuous_const.add continuous_norm
  have hJ (j : ℕ) (hj : j ≤ 3) : Continuous (J j) :=
    (continuous_iteratedDeriv_parameter hF hj).comp
      (continuous_laplaceBase.prodMk continuous_const)
  have hΦ (t : ℝ) : Continuous (scaledExponent F t) :=
    (hscale.pow 2).mul (hF.continuous.comp (continuous_laplaceBase.prodMk
      (continuous_const.mul (hscale.pow 2))))
  have h₁ : AEStronglyMeasurable X₁ μ :=
    ((hscale.pow 4).mul (hJ 1 (by decide))).aestronglyMeasurable
  have h₂ : AEStronglyMeasurable X₂ μ :=
    ((hscale.pow 6).mul ((hJ 2 (by decide)).div_const 2)).aestronglyMeasurable
  have hcoeff (u : E) : |X₁ u| ≤ C * (1 + ‖u‖)^8 ∧ |X₂ u| ≤ C * (1 + ‖u‖)^8 := by
    obtain ⟨h₁, h₂, _⟩ := htaylor (laplaceBase u) (laplaceBase_mem u)
    constructor
    · dsimp only [X₁]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (by
        have hp := pow_le_pow_right₀ (laplaceScale_one_le u) (by decide : 4 ≤ 8)
        simpa only [laplaceScale, mul_comm] using mul_le_mul_of_nonneg_right hp hC)
    · dsimp only [X₂]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (by
        have hp := pow_le_pow_right₀ (laplaceScale_one_le u) (by decide : 6 ≤ 8)
        simpa only [laplaceScale, mul_comm] using mul_le_mul_of_nonneg_right hp hC)
  have hexpand (t : ℝ) (u : E) (ht : 0 < t) (htt : t < t₀) (hχu : χ t u ≠ 0) :
      scaledExponent F t u = -H u + t*X₁ u + t^2*X₂ u + t^3*ρ t u ∧
      |ρ t u| ≤ C * (1+‖u‖)^8 ∧ scaledExponent F t u ≤ -(c * ‖u‖^2) := by
    obtain ⟨hw, hdec⟩ := hs t u ht htt hχu
    have hr' := (htaylor (laplaceBase u) (laplaceBase_mem u)).2.2 _
      ⟨by positivity, hw⟩
    refine ⟨?_, ?_, hdec⟩
    · dsimp [ρ]
      field_simp
      ring
    · dsimp only [ρ]
      rw [abs_div, abs_of_pos (pow_pos ht 3), div_le_iff₀ (pow_pos ht 3)]
      have he : scaledExponent F t u + H u - t*X₁ u - t^2*X₂ u =
          laplaceScale u ^ 2 * (F (laplaceBase u, t * laplaceScale u ^ 2) -
            (F (laplaceBase u,0) + (t * laplaceScale u ^ 2) * J 1 u +
              (t * laplaceScale u ^ 2)^2 * (J 2 u / 2))) := by
        simp only [H, scaledExponent, X₁, X₂, zero_mul]
        ring
      rw [he, abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hr' (by positivity)).trans_eq (by unfold laplaceScale; ring)
  obtain ⟨_, _, _, _, _, hz, _, hb⟩ := Bg.LaplaceTwo.proof μ (fun u => ‖u‖)
    H X₁ X₂ χ (scaledExponent F) ρ c r t₀ C 8 hc hr ht₀ hC (fun _ => norm_nonneg _)
      (gaussian_moment μ hc _) hH (hΦ 0).neg.aestronglyMeasurable h₁ h₂ hcoeff
      (fun t ht ht' => ((hm t ht ht').mul (hΦ t).rexp.measurable).aestronglyMeasurable)
      hχ hexpand
  have hμ : μ ≠ 0 := by
    intro h
    exact (Measure.IsOpenPosMeasure.open_pos (μ := μ) Set.univ isOpen_univ
      ⟨0, Set.mem_univ 0⟩) (by simp [h])
  exact ⟨_, _, _, hz hμ, hb⟩

end

end SigmaModel.DriftTorus
