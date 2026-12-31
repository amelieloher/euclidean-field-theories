module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

/-! Integration of uniform scalar derivative errors up to the endpoint, P2:L6443. -/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace SigmaModel

/-- A continuous function with bounded derivative error relative to an integrable
kernel is uniformly close to its tail integral once the terminal value is small. -/
theorem tailIntegral_error {A k : ℝ → ℝ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    (hA : ContinuousOn A (Ici 0)) (hk : ContinuousOn k (Ici 0))
    (hi : IntegrableOn k (Ioi 0))
    (hd : ∀ s ∈ Ioo 0 T, ∃ d, HasDerivAt A d s ∧ |d + k s| ≤ M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    |A t - (∫ s in Ioi t, k s)| ≤ |A T| + |∫ s in Ioi T, k s| + M * T := by
  let k₀ := fun s : ℝ => k (max 0 s)
  have hc : Continuous k₀ := by
    rw [← continuousOn_univ]
    exact hk.comp ((continuous_const.max continuous_id).continuousOn)
      (fun s _ => le_max_left _ _)
  let P := fun s : ℝ => ∫ x in (0 : ℝ)..s, k₀ x
  have hp : Continuous P := intervalIntegral.continuous_primitive
    (fun a b => hc.continuousOn.intervalIntegrable) _
  let H := fun s => A s + P s
  have hH : ContinuousOn H (Ici 0) := hA.add hp.continuousOn
  have hder (s : ℝ) (hs : s ∈ Ioo 0 T) :
      ∃ d, HasDerivAt H d s ∧ ‖d‖ ≤ M := by
    obtain ⟨d, hds, hb⟩ := hd s hs
    have hP := intervalIntegral.integral_hasDerivAt_right
      (hc.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := s))
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
    have he : k₀ s = k s := by simp [k₀, max_eq_right hs.1.le]
    rw [he] at hP
    exact ⟨d + k s, hds.add hP, hb⟩
  choose d hds hb using hder
  let L : ℝ≥0 := ⟨M, hM⟩
  have hl : LipschitzOnWith L H (Ioo 0 T) :=
    (convex_Ioo _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun s => if hs : s ∈ Ioo 0 T then d s hs else 0)
      (fun s hs => by simpa only [dite_eq_left hs] using (hds s hs).hasDerivWithinAt)
      (fun s hs => by
        rw [dite_eq_left hs]
        exact_mod_cast hb s hs)
  have hcl := hl.closure (hH.mono (by
    rw [closure_Ioo hT.ne]
    exact Icc_subset_Ici_self))
  rw [closure_Ioo hT.ne] at hcl
  have hdist := hcl.dist_le_mul T (right_mem_Icc.mpr hT.le) t ht
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hdist
  have hPdiff : P T - P t = (∫ s in Ioi t, k s) - (∫ s in Ioi T, k s) := by
    rw [intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Ioi_subset_Ioi ht.1)) ht.2]
    have he := intervalIntegral.integral_add_adjacent_intervals
      (hc.continuousOn.intervalIntegrable (μ := volume) (a := 0) (b := t))
      (hc.continuousOn.intervalIntegrable (μ := volume) (a := t) (b := T))
    have he' : (∫ s in t..T, k₀ s) = ∫ s in t..T, k s := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht.2]
      intro s hs
      simp [k₀, max_eq_right (ht.1.trans hs.1)]
    rw [he'] at he
    dsimp [P]
    linarith
  have hres : |A t - (∫ s in Ioi t, k s) - (A T - (∫ s in Ioi T, k s))| ≤ M * T := by
    have eq : A t - (∫ s in Ioi t, k s) - (A T - (∫ s in Ioi T, k s)) =
        -(H T - H t) := by dsimp [H]; linarith
    rw [eq, abs_neg]
    exact hdist.trans (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hM)
  calc
    |A t - (∫ s in Ioi t, k s)| ≤
        |A t - (∫ s in Ioi t, k s) - (A T - (∫ s in Ioi T, k s))| +
          |A T - (∫ s in Ioi T, k s)| := by
      have e := abs_add_le (A t - (∫ s in Ioi t, k s) - (A T - (∫ s in Ioi T, k s)))
        (A T - (∫ s in Ioi T, k s))
      rwa [sub_add_cancel] at e
    _ ≤ _ := by linarith [abs_sub (A T) (∫ s in Ioi T, k s)]
