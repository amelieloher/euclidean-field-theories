module

public import SigmaModel.Proofs.Drift.Finite.PartitionLaplace
import all SigmaModel.Proofs.Drift.Finite.PartitionLaplace

/-!
# Joint Laplace coefficients and integrability, L2217 and L2472–2475

Adapted from sigma-model,
`SigmaModel/Proofs/Drift/Finite/PartitionLaplace.lean`.

-/

public section

open MeasureTheory Filter Asymptotics Set Finset
open scoped Topology

namespace SigmaModel.DriftFiniteJoint

open DriftFinite

theorem scaled_coefficients_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) (hμ : μ ≠ 0)
    (F : (E × ℝ) × ℝ → ℝ) (hF : ContDiff ℝ 3 F) (χ : ℝ → E → ℝ)
    {r t₀ δ c : ℝ} (hr : 0 < r) (ht₀ : 0 < t₀) (hδ : 0 < δ) (hc : 0 < c)
    (hG : Integrable (fun u : E => (1 + ‖u‖) ^ (3 * 8 + 6) * Real.exp (-(c * ‖u‖ ^ 2))) μ) :
    let L (u : E) := 1 + ‖u‖
    let v (u : E) := ((L u)⁻¹ • u, ((L u)^2)⁻¹)
    let Φ (t : ℝ) (u : E) := L u ^ 2 * F (v u, t * L u ^ 2)
    let H (u : E) := -Φ 0 u
    let X (u : E) := L u ^ 4 * iteratedDeriv 1 (fun w => F (v u, w)) 0
    let Y (u : E) := L u ^ 6 * (iteratedDeriv 2 (fun w => F (v u, w)) 0 / 2)
    (∀ u, c * ‖u‖ ^ 2 ≤ H u) →
    (∀ t, 0 < t → t < t₀ → Measurable (χ t)) →
    (∀ t u, 0 < t → t < t₀ → 0 ≤ χ t u ∧ χ t u ≤ 1 ∧ (t * ‖u‖ ^ 2 ≤ r ^ 2 → χ t u = 1)) →
    (∀ t u, 0 < t → t < t₀ → χ t u ≠ 0 →
      t * L u ^ 2 ≤ δ ∧ Φ t u ≤ -(c * ‖u‖ ^ 2)) →
    let z := ∫ u, Real.exp (-H u) ∂μ
    let a := ∫ u, X u * Real.exp (-H u) ∂μ
    let b := ∫ u, (Y u + X u ^ 2 / 2) * Real.exp (-H u) ∂μ
    Integrable (fun u => X u * Real.exp (-H u)) μ ∧
    Integrable (fun u => Y u * Real.exp (-H u)) μ ∧
    Integrable (fun u => X u ^ 2 * Real.exp (-H u)) μ ∧
    0 < z ∧ (fun t => (∫ u, χ t u * Real.exp (Φ t u) ∂μ) -
      (z + t * a + t ^ 2 * b)) =O[𝓝[>] 0] (fun t => t ^ 3) := by
  intro L v Φ H X Y hH hm hχ hΦ z a b
  let S := Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hS : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C, hC, hT⟩ := uniform_parameter_taylor hS F hF hδ
  have hL (u : E) : 1 ≤ L u := le_add_of_nonneg_right (norm_nonneg _)
  have hLp (u : E) : 0 < L u := zero_lt_one.trans_le (hL u)
  have hv (u : E) : v u ∈ S := by
    constructor
    · change (L u)⁻¹ • u ∈ Metric.closedBall (0 : E) 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hLp u)), ← div_eq_inv_mul, div_le_one (hLp u)]
      exact le_add_of_nonneg_left zero_le_one
    · exact ⟨inv_nonneg.mpr (sq_nonneg _), inv_le_one_of_one_le₀ (one_le_pow₀ (hL u))⟩
  have hLc : Continuous L := continuous_const.add continuous_norm
  have hvc : Continuous v :=
    ((hLc.inv₀ fun u => (hLp u).ne').smul continuous_id).prodMk
      ((hLc.pow 2).inv₀ fun u => pow_ne_zero 2 (hLp u).ne')
  have hFc (t : ℝ) : Continuous (Φ t) :=
    (hLc.pow 2).mul (hF.continuous.comp (hvc.prodMk (continuous_const.mul (hLc.pow 2))))
  have hJ (k : ℕ) (hk : k ≤ 3) :
      Continuous (fun p => iteratedDeriv k (fun t => F (p, t)) 0) :=
    continuous_parameter_jet F k (hF.of_le (by exact_mod_cast hk))
  have hXc : Continuous X := (hLc.pow 4).mul ((hJ 1 (by decide)).comp hvc)
  have hYc : Continuous Y := (hLc.pow 6).mul (((hJ 2 (by decide)).comp hvc).div_const 2)
  obtain ⟨A, hA⟩ := hS.exists_bound_of_continuousOn (hJ 1 (by decide)).continuousOn
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hJ 2 (by decide)).continuousOn
  let D := max C (max A B)
  have hD : 0 ≤ D := hC.trans (le_max_left _ _)
  have hX (u : E) : |X u| ≤ D * (L u)^8 := by
    have h := ((hA _ (hv u)).trans (le_max_left A B)).trans (le_max_right C _)
    rw [Real.norm_eq_abs] at h
    change |L u ^ 4 * iteratedDeriv 1 (fun t => F (v u, t)) 0| ≤ _
    rw [abs_mul, abs_of_pos (pow_pos (hLp u) _), mul_comm]
    exact mul_le_mul h (pow_le_pow_right₀ (hL u) (by decide)) (by positivity) hD
  have hY (u : E) : |Y u| ≤ D * (L u)^8 := by
    have h := ((hB _ (hv u)).trans (le_max_right A B)).trans (le_max_right C _)
    rw [Real.norm_eq_abs] at h
    change |L u ^ 6 * (iteratedDeriv 2 (fun t => F (v u, t)) 0 / 2)| ≤ _
    rw [abs_mul, abs_of_pos (pow_pos (hLp u) _), mul_comm, abs_div, abs_two]
    exact mul_le_mul (by linarith only [h, hD]) (pow_le_pow_right₀ (hL u) (by decide))
      (by positivity) hD
  let ρ (t : ℝ) (u : E) :=
    (Φ t u + H u - t * X u - t ^ 2 * Y u) / t ^ 3
  have hE (t : ℝ) (u : E) (ht : 0 < t) (htt : t < t₀) (hu : χ t u ≠ 0) :
      Φ t u = -H u + t * X u + t ^ 2 * Y u + t ^ 3 * ρ t u ∧
      |ρ t u| ≤ D * (L u)^8 ∧ Φ t u ≤ -(c * ‖u‖^2) := by
    obtain ⟨hδ', hco⟩ := hΦ t u ht htt hu
    refine ⟨?_, ?_, hco⟩
    · dsimp only [ρ]
      field_simp
      ring
    · have hh := hT _ (hv u) _ ⟨by positivity, hδ'⟩
      have he : Φ t u + H u - t * X u - t ^ 2 * Y u =
          L u ^ 2 * (F (v u, t * L u ^ 2) - (F (v u,0) +
          (t * L u ^ 2) * iteratedDeriv 1 (fun w => F (v u, w)) 0 +
          (t * L u ^ 2) ^ 2 * (iteratedDeriv 2 (fun w => F (v u, w)) 0 / 2))) := by
        simp only [Φ, H, X, Y, zero_mul]
        ring
      change |(Φ t u + H u - t * X u - t ^ 2 * Y u) / t ^ 3| ≤ _
      rw [abs_div, abs_of_pos (pow_pos ht 3), div_le_iff₀ (pow_pos ht 3), he, abs_mul,
        abs_of_nonneg (sq_nonneg _)]
      calc
        _ ≤ L u ^ 2 * (C * (t * L u ^ 2) ^ 3) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
        _ ≤ L u ^ 2 * (D * (t * L u ^ 2) ^ 3) := by gcongr; exact le_max_left _ _
        _ = _ := by ring
  obtain ⟨_, hXi, _, hYi, hXXi, hz, _, he⟩ := Bg.LaplaceTwo.proof μ (fun u => ‖u‖)
    H X Y χ Φ ρ c r t₀ D 8 hc hr ht₀ hD (fun _ => norm_nonneg _) hG hH
    (hFc 0).neg.aestronglyMeasurable hXc.aestronglyMeasurable hYc.aestronglyMeasurable
    (fun u => ⟨hX u, hY u⟩)
    (fun t ht htt => ((hm t ht htt).mul (hFc t).rexp.measurable).aestronglyMeasurable) hχ hE
  exact ⟨hXi, hYi, hXXi, hz hμ, he⟩

end SigmaModel.DriftFiniteJoint
