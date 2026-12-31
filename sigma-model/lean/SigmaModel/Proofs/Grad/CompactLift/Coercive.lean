module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
A quadratic form on a finite coordinate space is positive definite if a bounded perturbation
of it has an integrable Gibbs weight.

Used for the target `GradCompactLift.Stmt` (Paper 2): its inputs do not require the precision
constant to be positive, and the positivity needed for the differentiation under the integral
follows from the integrability which the conditional coupling provides.
-/

public section

namespace SigmaModel.GradCompactLift

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

theorem quadratic_pos_of_integrable {κ : Type*} [Fintype κ]
    (B : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ℝ) (R : (κ → ℝ) → ℝ) {C b : ℝ} (hb : 0 < b)
    (hR : ∀ z, R z ≤ C) (hi : Integrable fun z => Real.exp (-b * (R z + B z z)))
    {z0 : κ → ℝ} (h0 : z0 ≠ 0) : 0 < B z0 z0 := by
  by_contra hcon
  have hQ : B z0 z0 ≤ 0 := not_lt.mp hcon
  set r : ℝ := ‖z0‖ / 3 with hr
  have hr0 : 0 < r := div_pos (norm_pos_iff.mpr h0) (by norm_num)
  set ℓ : (κ → ℝ) → ℝ := fun y => B z0 y + B y z0 with hℓ
  have hℓc : Continuous ℓ := (B z0).continuous.add (B.flip z0).continuous
  set S : Set (κ → ℝ) := ball 0 r ∩ {y | ℓ y ≤ 0} with hS
  have hSm : MeasurableSet S :=
    measurableSet_ball.inter (isClosed_le hℓc continuous_const).measurableSet
  -- the half ball has positive volume
  have hSv : volume S ≠ 0 := by
    intro h
    have h1 : ball (0 : κ → ℝ) r ⊆ S ∪ (Neg.neg ⁻¹' S) := by
      intro y hy
      rcases le_total (ℓ y) 0 with h2 | h2
      · exact Or.inl ⟨hy, h2⟩
      · refine Or.inr ⟨?_, ?_⟩
        · simpa [mem_ball_zero_iff] using hy
        · change ℓ (-y) ≤ 0
          have : ℓ (-y) = -ℓ y := by
            simp only [hℓ, map_neg, neg_apply]
            ring
          rw [this]
          linarith
    have h3 : volume (Neg.neg ⁻¹' S) = 0 := by
      have e : (Neg.neg ⁻¹' S) = ((-1 : ℝ) • ·) ⁻¹' S := by
        ext y
        simp
      rw [e, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0), h, mul_zero]
    have h4 := measure_mono_null h1 (measure_union_null h h3)
    exact (measure_ball_pos volume (0 : κ → ℝ) hr0).ne' h4
  -- the translates
  set T : ℕ → Set (κ → ℝ) := fun n => (fun y => y + (-(n : ℝ)) • z0) ⁻¹' S with hT
  have hTm (n : ℕ) : MeasurableSet (T n) := hSm.preimage (measurable_add_const _)
  have hTv (n : ℕ) : volume (T n) = volume S :=
    (measurePreserving_add_right volume ((-(n : ℝ)) • z0)).measure_preimage
      hSm.nullMeasurableSet
  have hdis : Pairwise (Function.onFun Disjoint T) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun y hy hy' => hnm ?_
    have h1 : ‖y + (-(n : ℝ)) • z0‖ < r := mem_ball_zero_iff.mp hy.1
    have h2 : ‖y + (-(m : ℝ)) • z0‖ < r := mem_ball_zero_iff.mp hy'.1
    have h3 : ‖((m : ℝ) - n) • z0‖ < 2 * r := by
      have e : ((m : ℝ) - n) • z0 = (y + (-(n : ℝ)) • z0) - (y + (-(m : ℝ)) • z0) := by
        module
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    rw [norm_smul, Real.norm_eq_abs] at h3
    have h4 : |(m : ℝ) - n| < 1 := by
      by_contra h
      have h5 := mul_le_mul_of_nonneg_right (not_lt.mp h) (norm_nonneg z0)
      rw [hr] at h3
      linarith [norm_pos_iff.mpr h0]
    have h6 : |(m : ℤ) - n| < 1 := by exact_mod_cast h4
    have h7 := Int.abs_lt_one_iff.mp h6
    omega
  -- the weight is bounded below on every translate
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : κ → ℝ) r).exists_bound_of_continuousOn
    (f := fun y => B y y) (B.continuous.clm_apply continuous_id).continuousOn
  set c : ℝ := Real.exp (-b * (C + M)) with hc
  have hlow (n : ℕ) (y : κ → ℝ) (hy : y ∈ T n) :
      c ≤ Real.exp (-b * (R y + B y y)) := by
    set u : κ → ℝ := y + (-(n : ℝ)) • z0 with hu
    have hu1 : ‖u‖ < r := mem_ball_zero_iff.mp hy.1
    have hu2 : ℓ u ≤ 0 := hy.2
    have hyu : y = u + (n : ℝ) • z0 := by
      rw [hu]
      module
    have h1 : B y y = B u u + (n : ℝ) * ℓ u + (n : ℝ) ^ 2 * B z0 z0 := by
      rw [hyu]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hℓ]
      ring
    have h2 : B u u ≤ M := by
      have := hM u (mem_closedBall_zero_iff.mpr hu1.le)
      exact (le_abs_self _).trans this
    have h3 : (n : ℝ) * ℓ u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hu2
    have h4 : (n : ℝ) ^ 2 * B z0 z0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hQ
    refine Real.exp_le_exp.mpr ?_
    have h5 : R y + B y y ≤ C + M := by linarith [hR y]
    nlinarith
  -- so the integral is infinite
  have h1 : ∫⁻ y, ENNReal.ofReal (Real.exp (-b * (R y + B y y))) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp
      hi.2).ne
  have h2 : ∑' _ : ℕ, ENNReal.ofReal c * volume S ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-b * (R y + B y y))) := by
    refine le_trans ?_ (setLIntegral_le_lintegral (⋃ n, T n) _)
    rw [lintegral_iUnion hTm hdis]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← hTv n, ← setLIntegral_const]
    exact setLIntegral_mono' (hTm n) fun y hy => ENNReal.ofReal_le_ofReal (hlow n y hy)
  rw [ENNReal.tsum_const_eq_top_of_ne_zero
    (mul_ne_zero (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hSv)] at h2
  exact h1 (top_le_iff.mp h2)

theorem coercive_of_pos {κ : Type*} [Fintype κ]
    (B : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ℝ) (h : ∀ z ≠ 0, 0 < B z z) :
    ∃ a : ℝ, 0 < a ∧ ∀ z, a * ‖z‖ ^ 2 ≤ B z z := by
  have hc : Continuous fun z => B z z := B.continuous.clm_apply continuous_id
  have hsm (t : ℝ) (z : κ → ℝ) : B (t • z) (t • z) = t ^ 2 * B z z := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rcases (sphere (0 : κ → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hz : z = 0 := by
      by_contra hz
      have : ‖z‖⁻¹ • z ∈ sphere (0 : κ → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
      rw [he] at this
      exact this
    simp [hz]
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : κ → ℝ) 1).exists_isMinOn hne hc.continuousOn
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu
      exact zero_ne_one hu
    refine ⟨B u u, h u hu0, fun z => ?_⟩
    rcases eq_or_ne z 0 with hz | hz
    · simp [hz]
    have hn := norm_ne_zero_iff.mpr hz
    have h1 : ‖z‖⁻¹ • z ∈ sphere (0 : κ → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 := hmin h1
    have h3 : B u u ≤ B (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) := h2
    rw [hsm, inv_pow] at h3
    have h4 : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
    have h5 := mul_le_mul_of_nonneg_right h3 h4.le
    rwa [mul_comm (‖z‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ h4.ne', mul_one] at h5

end SigmaModel.GradCompactLift
