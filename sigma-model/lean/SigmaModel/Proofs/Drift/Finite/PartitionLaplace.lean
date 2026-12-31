module

public import SigmaModel.Proofs.Bg.Complex.Laplace.LaplaceTwo
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # Pinned Laplace coefficient identification for DriftPartitionCoeffBounds, L2458–L2467 -/

public section

open Finset MeasureTheory Asymptotics Filter
open scoped Topology

namespace SigmaModel.DriftFinite

noncomputable section

theorem continuous_parameter_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × ℝ → ℝ) (j : ℕ) (hf : ContDiff ℝ j f) :
    Continuous (fun p => iteratedDeriv j (fun t => f (p, t)) 0) := by
  let L : ℝ →L[ℝ] E × ℝ := (0 : ℝ →L[ℝ] E).prod (ContinuousLinearMap.id ℝ ℝ)
  have h (p : E) : (fun t : ℝ => f (p, t)) = (fun u => f ((p, 0) + u)) ∘ L := by
    funext t
    simp [L]
  simp_rw [h, iteratedDeriv_eq_iteratedFDeriv]
  have he (p : E) : iteratedFDeriv ℝ j ((fun u => f ((p, 0) + u)) ∘ L) 0 (fun _ => 1) =
      iteratedFDeriv ℝ j f (p, 0) (fun _ => (0, 1)) := by
    have hp : ContDiff ℝ j (fun u => f ((p, 0) + u)) := hf.comp (by fun_prop)
    rw [L.iteratedFDeriv_comp_right hp _ le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_comp_add_left]
    simp [L]
  simp_rw [he]
  exact ((continuous_eval_const _).comp (hf.continuous_iteratedFDeriv le_rfl)).comp
    (by fun_prop)

private theorem continuous_parameter_jet_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E × ℝ → ℝ) (j : ℕ) (hf : ContDiff ℝ j f) :
    Continuous (fun p : E × ℝ => iteratedDeriv j (fun t => f (p.1, t)) p.2) := by
  let g : (E × ℝ) × ℝ → ℝ := fun p => f (p.1.1, p.1.2 + p.2)
  have hg : ContDiff ℝ j g := hf.comp
    (show ContDiff ℝ j (fun p : (E × ℝ) × ℝ => (p.1.1, p.1.2 + p.2)) by fun_prop)
  have H := continuous_parameter_jet g j hg
  convert H using 1
  funext p
  change iteratedDeriv j (fun t => f (p.1, t)) p.2 =
    iteratedDeriv j (fun t => f (p.1, p.2 + t)) 0
  simpa only [add_zero] using
    (congrFun (iteratedDeriv_comp_const_add j (fun t => f (p.1, t)) p.2) 0).symm

private theorem uniform_parameter_taylor {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} (hS : IsCompact S)
    (f : E × ℝ → ℝ) (hf : ContDiff ℝ 3 f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ S, ∀ t ∈ Set.Icc 0 δ,
      |f (p,t) - (f (p,0) + t * iteratedDeriv 1 (fun w => f (p,w)) 0 +
        t ^ 2 * (iteratedDeriv 2 (fun w => f (p,w)) 0 / 2))| ≤ C * t ^ 3 := by
  obtain ⟨B, hB⟩ := (hS.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuous_parameter_jet_at f 3 hf).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun p hp t ht => ?_⟩
  let g (w : ℝ) := f (p, w)
  have hg : ContDiff ℝ 3 g := hf.comp (by fun_prop)
  have hD (j : ℕ) (hj : j ≤ 3) (w : ℝ) (hw : w ∈ Set.Icc 0 δ) :
      iteratedDerivWithin j g (Set.Icc 0 δ) w = iteratedDeriv j g w :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hδ)
      (hg.of_le (by exact_mod_cast hj)).contDiffAt hw
  have hcoeff : taylorWithinEval g 2 (Set.Icc 0 δ) 0 t =
      g 0 + t * iteratedDeriv 1 g 0 + t ^ 2 * (iteratedDeriv 2 g 0 / 2) := by
    rw [show (2 : ℕ) = (0+1)+1 from rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval]
    simp only [hD _ (by decide : (0+1+1 : ℕ) ≤ 3) _ ⟨le_rfl, hδ.le⟩,
      hD _ (by decide : (0+1 : ℕ) ≤ 3) _ ⟨le_rfl, hδ.le⟩]
    norm_num [smul_eq_mul]
    ring
  have h := taylor_mean_remainder_bound (n := 2) (C := max 0 B)
    hδ.le hg.contDiffOn ht fun w hw => by
      rw [hD 3 le_rfl _ hw]
      exact (hB (p,w) ⟨hp,hw⟩).trans (le_max_right _ _)
  rw [hcoeff, Real.norm_eq_abs] at h
  refine h.trans ?_
  norm_num
  nlinarith only [mul_nonneg (le_max_left 0 B) (pow_nonneg ht.1 3)]

theorem scaled_coefficients_exact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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
  obtain ⟨_, _, _, _, _, hz, _, he⟩ := Bg.LaplaceTwo.proof μ (fun u => ‖u‖)
    H X Y χ Φ ρ c r t₀ D 8 hc hr ht₀ hD (fun _ => norm_nonneg _) hG hH
    (hFc 0).neg.aestronglyMeasurable hXc.aestronglyMeasurable hYc.aestronglyMeasurable
    (fun u => ⟨hX u, hY u⟩)
    (fun t ht htt => ((hm t ht htt).mul (hFc t).rexp.measurable).aestronglyMeasurable) hχ hE
  exact ⟨hz hμ, he⟩

end
end SigmaModel.DriftFinite

