module

public import Phi44.Defs.S12.WeakCalculus
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Compactly supported cutoffs for the extension of (e.chain) to weak gradients. -/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal ContDiff Topology

namespace Phi44.Proofs.EChain

variable {X : Type*} [Fintype X]

section Partial
variable [DecidableEq X]

theorem smoothPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (X → ℝ) → E} (ha : ContDiff ℝ ∞ a) (i : X) :
    ContDiff ℝ ∞ (partialAt a i) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [Fintype X] in
theorem compactPartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : (X → ℝ) → E} (ha : HasCompactSupport a) (i : X) :
    HasCompactSupport (partialAt a i) :=
  ha.fderiv_apply (𝕜 := ℝ) _

end Partial

private noncomputable def centeredBump : ContDiffBump (0 : X → ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def cutoff (n : ℕ) (z : X → ℝ) : ℝ :=
  (centeredBump (X := X) : (X → ℝ) → ℝ) (((n : ℝ) + 1)⁻¹ • z)

theorem cutoffSmooth (n : ℕ) : ContDiff ℝ ∞ (cutoff (X := X) n) :=
  (centeredBump (X := X)).contDiff.comp (contDiff_id.const_smul _)

theorem cutoffCompact (n : ℕ) : HasCompactSupport (cutoff (X := X) n) := by
  let r : ℝ := n + 1
  have hr : r ≠ 0 := by positivity
  exact (centeredBump (X := X)).hasCompactSupport.comp_smul (inv_ne_zero hr)

theorem cutoffRange (n : ℕ) (z : X → ℝ) : 0 ≤ cutoff n z ∧ cutoff n z ≤ 1 :=
  ⟨(centeredBump (X := X)).nonneg, (centeredBump (X := X)).le_one⟩

theorem cutoffEventuallyOne (z : X → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ w ∈ ball z 1, cutoff n w = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (‖z‖ + 1)
  filter_upwards [eventually_ge_atTop N] with n hn w hw
  have hn' : 0 < (n : ℝ) + 1 := by positivity
  have hnorm : ‖w‖ ≤ (n : ℝ) + 1 := by
    calc
      ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa only [sub_add_cancel] using norm_add_le (w - z) z
      _ ≤ ‖z‖ + 1 := by
        have hdist : ‖w - z‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hw
        linarith only [hdist]
      _ ≤ (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)
  apply (centeredBump (X := X)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le)]
  change ((n : ℝ) + 1)⁻¹ * ‖w‖ ≤ 1
  rw [inv_mul_eq_div, div_le_one hn']
  exact hnorm

variable [DecidableEq X]

theorem cutoffDerivativeEventuallyZero (z : X → ℝ) (i : X) :
    ∀ᶠ n : ℕ in atTop, partialAt (cutoff n) i z = 0 := by
  filter_upwards [cutoffEventuallyOne z] with n hn
  have he : cutoff n =ᶠ[𝓝 z] fun _ => 1 :=
    Filter.Eventually.mono (ball_mem_nhds z zero_lt_one) fun w hw => hn w hw
  simp [partialAt, he.fderiv_eq]

theorem cutoffDerivativeBound :
    ∃ B : X → ℝ, (∀ i, 0 ≤ B i) ∧ ∀ n z i, |partialAt (cutoff n) i z| ≤ B i := by
  have h (i : X) : ∃ C : ℝ, ∀ z, ‖partialAt (centeredBump (X := X) : (X → ℝ) → ℝ) i z‖ ≤ C :=
    (smoothPartial (centeredBump (X := X)).contDiff i).continuous.bounded_above_of_compact_support
      (compactPartial (centeredBump (X := X)).hasCompactSupport i)
  choose B hB using h
  refine ⟨B, fun i => (norm_nonneg _).trans (hB i 0), fun n z i => ?_⟩
  let r := ((n : ℝ) + 1)⁻¹
  let T : (X → ℝ) →L[ℝ] (X → ℝ) := r • ContinuousLinearMap.id ℝ _
  have hr : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have he : partialAt (cutoff n) i z = r * partialAt (centeredBump (X := X) : (X → ℝ) → ℝ) i (T z) := by
    change fderiv ℝ ((centeredBump (X := X) : (X → ℝ) → ℝ) ∘ T) z (Pi.single i 1) = _
    rw [fderiv_comp _ ((centeredBump (X := X)).contDiff.differentiable (n := ∞) (by simp) _)
      T.differentiableAt, ContinuousLinearMap.comp_apply, T.fderiv]
    change fderiv ℝ (centeredBump (X := X) : (X → ℝ) → ℝ) (T z) (r • Pi.single i 1) = _
    rw [map_smul]
    rfl
  rw [he, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right hr₁ (abs_nonneg _)).trans (by
    simpa only [one_mul, Real.norm_eq_abs] using hB i (T z))

end Phi44.Proofs.EChain
