module

public import SigmaModel.Statements.Cluster.Profile
import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
import SigmaModel.Proofs.Cluster.Profile.Values
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Differentiation of the annular profile

Auxiliary facts for `ScreenProfile`, x.s1415.profile, L5856–L5860.
We apply the parameter-integral jet theorem to Lebesgue measure on the integration interval.
-/

public section

open MeasureTheory Set

namespace SigmaModel.ScreenProfile

private theorem cutoff_jet_eq_const {χ : Amb 2 → ℝ} {i : ℕ} (hi : i ≠ 0) {z : Amb 2}
    {c : ℝ} (he : χ =ᶠ[nhds z] fun _ => c) : iteratedFDeriv ℝ i χ z = 0 := by
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi]
  rfl

theorem cutoff_jet_zero_of_small {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    {i : ℕ} (hi : i ≠ 0) {z : Amb 2} (hz : ‖z‖ < 1) :
    iteratedFDeriv ℝ i χ z = 0 := by
  apply cutoff_jet_eq_const hi (c := 1)
  filter_upwards [(continuous_norm.continuousAt (x := z)).eventually_lt
    continuousAt_const hz] with y hy
  exact hχ.2.2.1 y hy.le

theorem cutoff_jet_zero_of_large {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    (i : ℕ) {z : Amb 2} (hz : 2 < ‖z‖) :
    iteratedFDeriv ℝ i χ z = 0 := by
  have he : χ =ᶠ[nhds z] fun _ => (0 : ℝ) := by
    filter_upwards [continuousAt_const.eventually_lt
      (continuous_norm.continuousAt (x := z)) hz] with y hy
    exact hχ.2.2.2 y hy.le
  cases i with
  | zero =>
    ext m
    exact (iteratedFDeriv_zero_apply m).trans he.eq_of_nhds
  | succ i => exact cutoff_jet_eq_const (Nat.succ_ne_zero i) he

theorem cutoff_jet_bounded {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Amb 2) 2).exists_bound_of_continuousOn
    (hχ.1.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 2
  · exact (hM z (by simpa using hz)).trans (le_max_right _ _)
  · rw [cutoff_jet_zero_of_large hχ i (lt_of_not_ge hz), norm_zero]
    exact le_max_left _ _

private theorem integrand_smooth {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => χ (t⁻¹ • z) / t) := by
  exact (hχ.1.comp (contDiff_const_smul t⁻¹)).div_const t

theorem integrand_jet {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ)
    (i : ℕ) (z : Amb 2) (t : ℝ) :
    iteratedFDeriv ℝ i (fun y => χ (t⁻¹ • y) / t) z =
      (t⁻¹) ^ (i + 1) • iteratedFDeriv ℝ i χ (t⁻¹ • z) := by
  simp only [div_eq_mul_inv, mul_comm _ (t⁻¹), ← smul_eq_mul (a := t⁻¹)]
  have hc : ContDiff ℝ i (fun y : Amb 2 => χ (t⁻¹ • y)) :=
    (hχ.1.of_le (by simp)).comp (contDiff_const_smul t⁻¹)
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt]
  rw [iteratedFDeriv_comp_const_smul _ (hχ.1.of_le (by simp)), smul_smul, pow_succ']

theorem integral_jet {χ : Amb 2 → ℝ} (hχ : IsScreenCutoff χ) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (r : ℕ) :
    ContDiff ℝ r (fun z => ∫ t in u..v, χ (t⁻¹ • z) / t) ∧
      ∀ z (i : ℕ), i ≤ r →
        iteratedFDeriv ℝ i (fun y => ∫ t in u..v, χ (t⁻¹ • y) / t) z =
          ∫ t in Ioc u v, iteratedFDeriv ℝ i (fun y => χ (t⁻¹ • y) / t) z := by
  choose M hM0 hM using cutoff_jet_bounded hχ
  let B := ∑ j ∈ Finset.range (r + 1), u⁻¹ ^ (j + 1) * M j
  let F (z : Amb 2) (t : ℝ) := χ (t⁻¹ • z) / t
  let μ : Measure ℝ := volume.restrict (Ioc u v)
  have hcd : ∀ᵐ t ∂μ, ContDiffOn ℝ r (F · t) univ :=
    ae_of_all _ fun t => ((integrand_smooth hχ t).of_le (by simp)).contDiffOn
  have hmeas (z : Amb 2) : AEStronglyMeasurable (F z) μ := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro t ht
    have ht0 : t ≠ 0 := (hu.trans ht.1).ne'
    exact ((hχ.1.continuous.continuousAt.comp
      ((continuousAt_inv₀ ht0).smul continuousAt_const)).div
        continuousAt_id ht0).continuousWithinAt
  have hdom (t : ℝ) (ht : t ∈ Ioc u v) (z : Amb 2) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (F · t) z‖ ≤ B := by
    have ht0 := hu.trans ht.1
    dsimp only [F]
    rw [integrand_jet hχ, norm_smul, norm_pow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    have htu := (inv_le_inv₀ ht0 hu).mpr ht.1.le
    calc
      _ ≤ u⁻¹ ^ (j + 1) * M j := mul_le_mul
        (pow_le_pow_left₀ (inv_pos.mpr ht0).le htu _) (hM j _) (norm_nonneg _) (by positivity)
      _ ≤ B := Finset.single_le_sum (f := fun k => u⁻¹ ^ (k + 1) * M k)
        (fun k _ => mul_nonneg (by positivity) (hM0 k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have J := Bg.ParametricIntegralJet.proof (𝕜 := ℝ) μ r univ F (fun _ => B)
    isOpen_univ (integrable_const B)
    (Bg.IteratedFDerivMeasurable.proof μ r univ F isOpen_univ (fun z _ => hmeas z) hcd)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      ⟨((integrand_smooth hχ t).of_le (by simp)).contDiffOn, fun z _ j hj => hdom t ht z j hj⟩)
  simp_rw [intervalIntegral.integral_of_le huv]
  exact ⟨contDiffOn_univ.mp J.1, fun z i hi => ((J.2 z (mem_univ z)).1 i hi).2⟩

end SigmaModel.ScreenProfile
