module

public import SigmaModel.Proofs.Compact.Profiles.Penalty
public import Mathlib.Analysis.Calculus.MeanValue

/-! Uniform scalar penalty derivative bounds for CompactReplaceSingleSite
(P2:L1400–1404). The penalty is differentiated in squared chord length. -/

public section

namespace SigmaModel.Replace
open Compact CompactProfiles MeasureTheory Set

noncomputable section

def penaltyPrimitive (d : Tests) (r : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..r, growth (fun s => 1 - d.penProfile.f s) (v/d.δ) - 1

theorem penaltyPrimitive_eq (d : Tests) (t : ℝ) :
    d.B d.δ t = penaltyPrimitive d (t^2/2) := by
  rw [Tests.B, penalty, penaltyPrimitive]

theorem penaltyPrimitive_hasDerivAt (d : Tests) (r : ℝ) :
    HasDerivAt (penaltyPrimitive d)
      (growth (fun s => 1 - d.penProfile.f s) (r/d.δ) - 1) r := by
  have hc : Continuous (fun v => growth (fun s => 1-d.penProfile.f s) (v/d.δ)-1) :=
    ((growth_smooth d.penProfile).continuous.comp (by fun_prop)).sub continuous_const
  exact primitive_hasDerivAt isOpen_univ ordConnected_univ hc.continuousOn
    (a := 0) (x := r) (mem_univ _) (mem_univ _)

theorem penaltyPrimitive_deriv (d : Tests) :
    deriv (penaltyPrimitive d) =
      fun r => growth (fun s => 1-d.penProfile.f s) (r/d.δ)-1 := by
  funext r
  exact (penaltyPrimitive_hasDerivAt d r).deriv

theorem penaltyPrimitive_smooth (d : Tests) :
    ContDiff ℝ (↑(⊤ : ENat)) (penaltyPrimitive d) := by
  have hc : ContDiff ℝ (↑(⊤ : ENat)) (fun v => growth (fun s => 1-d.penProfile.f s)
      (v/d.δ)-1) := ((growth_smooth d.penProfile).comp (by fun_prop)).sub contDiff_const
  exact contDiffOn_univ.mp (primitive_smoothOn isOpen_univ ordConnected_univ hc.contDiffOn
    (a := 0) (mem_univ _))

private theorem uniform_growth_two (f : PassProfile 1 2) :
    growth (fun s => 1-f.f s) 2 ≤ Real.exp 1 := by
  let g := fun v => (1-f.f v)/v
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v = 0
    · subst v
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<1 by norm_num)] with x hx
      simp [g, f.one x hx.le]
    · exact (continuous_const.sub f.smooth.continuous).continuousAt.div continuousAt_id hv
  have hi : ∫ v in (0:ℝ)..2, g v ≤ ∫ _v in (0:ℝ)..2, (1:ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro x hx
    by_cases h : x ≤ 1
    · simp [g, f.one x h]
    · exact (div_le_one (by linarith)).mpr (by linarith [(f.bounds x).1])
  simp at hi
  unfold growth
  apply Real.exp_le_exp.mpr
  change 1/4*(∫ v in (0:ℝ)..2, g v) ≤ 1
  linarith

private theorem uniform_growth (f : PassProfile 1 2) {s : ℝ} (hs : 0 ≤ s) :
    growth (fun v => 1-f.f v) s ≤ Real.exp 1 * (1+s^(1/4:ℝ)) := by
  by_cases h : s ≤ 2
  · exact ((growth_monotone f hs (by norm_num : (2:ℝ)∈Ici 0) h).trans
      (uniform_growth_two f)).trans (le_mul_of_one_le_right (Real.exp_nonneg _)
        (by linarith [Real.rpow_nonneg hs (1/4:ℝ)]))
  · rw [growth_power f (by linarith)]
    have he : 1 ≤ (2:ℝ)^(1/4:ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    have ht : growth (fun v => 1-f.f v) 2 / (2:ℝ)^(1/4:ℝ) ≤ Real.exp 1 :=
      (div_le_self (Real.exp_nonneg _) he).trans (uniform_growth_two f)
    have h' := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hs (1/4:ℝ))
    linarith [Real.exp_pos 1]

/-- Uniform derivative bounds on the squared-chord range of the unit sphere. -/
theorem penaltyPrimitive_bounds (d : Tests) (hδ : 0 < d.δ) (hδ1 : d.δ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hr2 : r ≤ 2) :
    let B := 4*Real.exp 1 * d.δ^(-5/4:ℝ)
    |deriv (penaltyPrimitive d) r| ≤ B ∧
    |deriv (deriv (penaltyPrimitive d)) r| ≤ B := by
  let w := growth (fun s => 1-d.penProfile.f s)
  have hs : 0 ≤ r/d.δ := div_nonneg hr hδ.le
  have hpow : (r/d.δ)^(1/4:ℝ) ≤ 2*d.δ^(-1/4:ℝ) := by
    rw [Real.div_rpow hr hδ.le, show (-1/4:ℝ) = -(1/4) by ring,
      Real.rpow_neg hδ.le, div_eq_mul_inv]
    gcongr
    exact (Real.rpow_le_rpow hr hr2 (by norm_num)).trans
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
  have hpow1 : 1 ≤ d.δ^(-1/4:ℝ) := by
    have h := Real.rpow_le_rpow_of_nonpos hδ hδ1 (by norm_num : (-1/4:ℝ) ≤ 0)
    simpa using h
  have hw : w (r/d.δ) ≤ 3*Real.exp 1*d.δ^(-1/4:ℝ) := by
    have hh := uniform_growth d.penProfile hs
    dsimp [w]
    nlinarith [mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg 1),
      mul_le_mul_of_nonneg_left hpow1 (Real.exp_nonneg 1)]
  have hd : deriv (deriv (penaltyPrimitive d)) r = deriv w (r/d.δ)/d.δ := by
    rw [penaltyPrimitive_deriv]
    have hd' := ((growth_smooth d.penProfile).differentiable (by simp) (r/d.δ)).hasDerivAt
    have hh := (hd'.comp r ((hasDerivAt_id r).div_const d.δ)).sub_const 1
    simpa [w, div_eq_mul_inv] using hh.deriv
  have he : d.δ^(-5/4:ℝ) = d.δ^(-1/4:ℝ)/d.δ := by
    calc
      _ = d.δ^((-1/4:ℝ)+(-1:ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hδ, Real.rpow_neg_one]; simp [div_eq_mul_inv]
  have hB : 3*Real.exp 1*d.δ^(-1/4:ℝ) ≤ 4*Real.exp 1*d.δ^(-5/4:ℝ) := by
    rw [he]
    have h := (le_div_iff₀ hδ).mpr (show d.δ^(-1/4:ℝ)*d.δ ≤ d.δ^(-1/4:ℝ) from
      mul_le_of_le_one_right (Real.rpow_nonneg hδ.le _) hδ1)
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_nonneg 1)
    have h'' := mul_nonneg (Real.exp_nonneg 1) (Real.rpow_nonneg hδ.le (-1/4:ℝ))
    linarith
  dsimp only
  constructor
  · rw [penaltyPrimitive_deriv, abs_of_nonneg (sub_nonneg.mpr (growth_ge_one _ hs))]
    exact (sub_le_self _ zero_le_one).trans (hw.trans hB)
  · rw [hd]
    by_cases h : r/d.δ ≤ 1
    · rw [growth_deriv, d.penProfile.one _ h]
      simp
      positivity
    · have hs' : 1 < r/d.δ := lt_of_not_ge h
      have hder := growth_deriv_bounds d.penProfile hs
      have hnon : 0 ≤ deriv w (r/d.δ) :=
        nonneg_of_mul_nonneg_right hder.1 (by linarith)
      have hle : deriv w (r/d.δ) ≤ w (r/d.δ) := by
        have h' := mul_le_mul_of_nonneg_right hs'.le hnon
        nlinarith [hder.2, Real.exp_pos ((1/4) * ∫ v in (0:ℝ)..r/d.δ,
          (1-d.penProfile.f v)/v)]
      rw [abs_of_nonneg (div_nonneg hnon hδ.le), he]
      rw [← mul_div_assoc]
      apply (div_le_div_iff_of_pos_right hδ).mpr
      nlinarith [hle, hw, Real.exp_pos 1, Real.rpow_nonneg hδ.le (-1/4:ℝ)]

end
end SigmaModel.Replace

