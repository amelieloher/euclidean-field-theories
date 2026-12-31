module

public import SigmaModel.Statements.Lift.Chart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniform radial clipping for the flat score

The radial cutoff from L3875 and L3883 becomes a fixed function after rescaling
the tangent coordinate by `(log b)^60`.
-/

public section

open Filter Set

namespace SigmaModel.LiftFlatScore

/-- The cutoff in coordinates divided by the plateau radius. -/
noncomputable def unitClip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  Bg.descendingCutoff 1 2 ‖v‖ • v

theorem unitClip_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    unitClip v = Bg.descendingCutoff 1 2 ‖v‖ • v := by simp [unitClip]

theorem unitClip_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : ‖v‖ ≤ 1) : unitClip v = v := by
  have h : (‖v‖ - 1) / ((2 : ℝ) - 1) ≤ 0 := by linarith
  simp [unitClip, Bg.descendingCutoff, Real.smoothTransition.zero_of_nonpos h]

theorem unitClip_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : 2 ≤ ‖v‖) : unitClip v = 0 := by
  have h : 1 ≤ (‖v‖ - 1) / ((2 : ℝ) - 1) := by linarith
  simp [unitClip, Bg.descendingCutoff, Real.smoothTransition.one_of_one_le h]

theorem norm_unitClip_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖unitClip v‖ ≤ 2 := by
  by_cases hv : 2 ≤ ‖v‖
  · rw [unitClip_eq_zero hv, norm_zero]
    norm_num
  let f := Real.smoothTransition ((‖v‖ - 1) / ((2 : ℝ) - 1))
  have hf : 0 ≤ f ∧ f ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  change ‖(1 - f) • v‖ ≤ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hf.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf.1])).trans (le_of_not_ge hv)

theorem contDiff_unitClip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ) : ContDiff ℝ r (unitClip : E → E) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst v
    have he : (unitClip : E → E) =ᶠ[nhds 0] id := by
      filter_upwards [(continuous_norm.continuousAt (x := (0 : E))).eventually_lt
        continuousAt_const (by simp : ‖(0 : E)‖ < (1 : ℝ))] with y hy
      exact unitClip_eq_self hy.le
    exact contDiffAt_id.congr_of_eventuallyEq he
  · have hn : ContDiffAt ℝ r (fun x : E => (‖x‖ - 1) / ((2 : ℝ) - 1)) v :=
      ((contDiffAt_norm ℝ hv).sub contDiffAt_const).div_const _
    exact (contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp v hn)).smul contDiffAt_id

theorem norm_iteratedFDeriv_unitClip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ v : E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j unitClip v‖ ≤ C := by
  classical
  have h (j : Fin (r + 1)) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ v : E, ‖iteratedFDeriv ℝ j unitClip v‖ ≤ c := by
    have hc : Continuous (fun v : E => ‖iteratedFDeriv ℝ j unitClip v‖) :=
      ((contDiff_unitClip r).continuous_iteratedFDeriv (by
        exact_mod_cast Nat.le_of_lt_succ j.isLt)).norm
    obtain ⟨c, hc'⟩ := (isCompact_closedBall (0 : E) 2).bddAbove_image hc.continuousOn
    refine ⟨max 0 c, le_max_left _ _, fun v => ?_⟩
    by_cases hv : ‖v‖ ≤ 2
    · have hv' : v ∈ Metric.closedBall (0 : E) 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hv
      exact (hc' (mem_image_of_mem _ hv')).trans (le_max_right _ _)
    · have he : (unitClip : E → E) =ᶠ[nhds v] fun _ => 0 := by
        filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt
          (lt_of_not_ge hv)] with w hw
        exact unitClip_eq_zero hw.le
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      have he' : iteratedFDeriv ℝ (j : ℕ) (fun _ : E => (0 : E)) v = 0 := by simp
      simp [he']
  choose c hc h using h
  refine ⟨1 + ∑ j, c j, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hc _),
    fun v j hj => ?_⟩
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (h i v).trans ((Finset.single_le_sum (fun k _ => hc k) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one))

theorem clip_eq_unitClip {n : ℕ} (e : Sph n) (s : ℝ) (hs : 0 < s) (z : Bg.SpinTangent e) :
    spinChartClip (s ^ 3) z = s ^ 60 • unitClip ((s ^ 60)⁻¹ • z) := by
  have hR : 0 < s ^ 60 := pow_pos hs _
  have he : (s ^ 3) ^ 20 = s ^ 60 := by rw [← pow_mul]
  rw [spinChartClip, he, unitClip, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hR), smul_smul, smul_smul,
    div_eq_inv_mul ‖z‖, mul_comm (s ^ 60), mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

end SigmaModel.LiftFlatScore
