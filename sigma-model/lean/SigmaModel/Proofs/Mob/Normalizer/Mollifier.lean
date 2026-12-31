module

public import SigmaModel.Defs.Mob.Direction
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Scalar mollification for `MobNormalizer.Stmt`, L5297–L5303. -/

public section

namespace SigmaModel.MobNormalizer

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem exists_mollifier : ∃ ρ : ℝ → ℝ, IsMobMollifier ρ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.normed_neg, f.nonneg_normed, ?_,
    f.integrable_normed, f.integral_normed⟩
  intro u hu
  by_contra h
  have hm : u ∈ Function.support (f.normed volume) := h
  rw [f.support_normed_eq] at hm
  have : |u| < 1 := by simpa [f, Metric.mem_ball, Real.dist_eq] using hm
  linarith

private theorem compact_support {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) :
    HasCompactSupport ρ := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro u hu
  apply hρ.2.2.2.1
  by_contra hn
  exact hu (abs_le.mp (le_of_not_gt hn))

/-- Smoothing a scalar maximum by a compactly supported smooth density. -/
theorem smooth_max {ρ : ℝ → ℝ} (hρ : ContDiff ℝ (↑(⊤ : ℕ∞)) ρ)
    (hc : HasCompactSupport ρ) {a : ℝ} (ha : a ≠ 0) (d : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun r : ℝ => ∫ u, max (r - a * u) d * ρ u) := by
  let g : ℝ → ℝ := fun x => max (a * x) d
  have hg : LocallyIntegrable g volume :=
    (continuous_const.mul continuous_id |>.max continuous_const).locallyIntegrable
  have hs := hc.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ hg
  have hcomp : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun r : ℝ => r / a) := contDiff_id.div_const a
  convert hs.comp hcomp using 1
  funext r
  change (∫ u, max (r - a * u) d * ρ u) =
    ∫ u, ρ u * max (a * (r / a - u)) d
  congr 1
  funext u
  have he : a * (r / a) = r := by field_simp
  rw [mul_comm, mul_sub, he]

private theorem first_moment {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) :
    ∫ u, u * ρ u = 0 := by
  have h := integral_neg_eq_self (fun u => u * ρ u) volume
  have he : ∀ u, ρ (-u) = ρ u := hρ.2.1
  simp only [he, neg_mul, integral_neg] at h
  linarith

private theorem integrable_mul_density {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun u => f u * ρ u) :=
  (hf.mul hρ.1.continuous).integrable_of_hasCompactSupport
    (compact_support hρ).mul_left

private theorem integral_affine {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (r a : ℝ) :
    ∫ u, (r - a * u) * ρ u = r := by
  have hi : Integrable (fun u => u * ρ u) := integrable_mul_density hρ continuous_id
  simp_rw [sub_mul, mul_assoc]
  rw [integral_sub (hρ.2.2.2.2.1.const_mul r)
      (hi.const_mul a),
    integral_const_mul, integral_const_mul, first_moment hρ, hρ.2.2.2.2.2]
  ring

theorem denom_smooth {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ)
    {c b : ℝ} (ha : c * mobEpsilon b ≠ 0) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDenom ρ c b) :=
  smooth_max hρ.1 (compact_support hρ) ha _

private theorem integrable_denom {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b r : ℝ) :
    Integrable (fun u => max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b) * ρ u) :=
  integrable_mul_density hρ (by fun_prop)

theorem denom_lower {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b r : ℝ) :
    1 - 3 * c * mobEpsilon b ≤ mobDenom ρ c b r := by
  unfold mobDenom
  calc
    _ = ∫ u, (1 - 3 * c * mobEpsilon b) * ρ u := by
      rw [integral_const_mul, hρ.2.2.2.2.2, mul_one]
    _ ≤ _ := integral_mono (hρ.2.2.2.2.1.const_mul _) (integrable_denom hρ c b r)
      fun u => mul_le_mul_of_nonneg_right (le_max_right _ _) (hρ.2.2.1 u)

theorem denom_ge_radius {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b r : ℝ) :
    r ≤ mobDenom ρ c b r := by
  unfold mobDenom
  calc
    r = ∫ u, (r - c * mobEpsilon b * u) * ρ u := (integral_affine hρ r _).symm
    _ ≤ _ := integral_mono (integrable_mul_density hρ (by fun_prop))
      (integrable_denom hρ c b r)
      fun u => mul_le_mul_of_nonneg_right (le_max_left _ _) (hρ.2.2.1 u)

theorem denom_const {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 ≤ c * mobEpsilon b) (hr : r ≤ 1 - 4 * c * mobEpsilon b) :
    mobDenom ρ c b r = 1 - 3 * c * mobEpsilon b := by
  unfold mobDenom
  calc
    _ = ∫ u, (1 - 3 * c * mobEpsilon b) * ρ u := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : |u| ≤ 1
      · rw [max_eq_right]
        have h := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ha
        linarith
      · rw [hρ.2.2.2.1 u (lt_of_not_ge hu), mul_zero, mul_zero]
    _ = _ := by rw [integral_const_mul, hρ.2.2.2.2.2, mul_one]

theorem denom_exact {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) {c b r : ℝ}
    (ha : 0 ≤ c * mobEpsilon b) (hr : 1 - 2 * c * mobEpsilon b ≤ r) :
    mobDenom ρ c b r = r := by
  unfold mobDenom
  calc
    _ = ∫ u, (r - c * mobEpsilon b * u) * ρ u := by
      apply integral_congr_ae
      filter_upwards [] with u
      by_cases hu : |u| ≤ 1
      · rw [max_eq_left]
        have h := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 ha
        linarith
      · rw [hρ.2.2.2.1 u (lt_of_not_ge hu), mul_zero, mul_zero]
    _ = _ := integral_affine hρ r _

theorem denom_increment {ρ : ℝ → ℝ} (hρ : IsMobMollifier ρ) (c b : ℝ)
    {r s : ℝ} (hrs : r ≤ s) :
    mobDenom ρ c b r ≤ mobDenom ρ c b s ∧
      mobDenom ρ c b s ≤ mobDenom ρ c b r + (s - r) := by
  unfold mobDenom
  constructor
  · exact integral_mono (integrable_denom hρ c b r) (integrable_denom hρ c b s)
      fun u => mul_le_mul_of_nonneg_right (max_le_max_right _ (by linarith)) (hρ.2.2.1 u)
  · calc
      _ ≤ ∫ u, (max (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b)) * ρ u +
          (s - r) * ρ u := by
        refine integral_mono (integrable_denom hρ c b s)
          ((integrable_denom hρ c b r).add (hρ.2.2.2.2.1.const_mul (s - r))) ?_
        intro u
        dsimp
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (hρ.2.2.1 u)
        apply max_le
        · have h := le_max_left (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b)
          linarith
        · have h := le_max_right (r - c * mobEpsilon b * u) (1 - 3 * c * mobEpsilon b)
          linarith
      _ = _ := by
        rw [integral_add (integrable_denom hρ c b r) (hρ.2.2.2.2.1.const_mul _),
          integral_const_mul, hρ.2.2.2.2.2, mul_one]

end

end SigmaModel.MobNormalizer
