module

public import Phi44Eps.Statements.S10.Calculus
public import Phi44Eps.Proofs.S10.Calculus.Localize
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The functions `z ↦ ∫ ∏ q_i(a + z_i) da` are test functions for the evolution

For unit tests `q_i` the function `tupleInt q` is bounded and in `C¹` with a bounded Lipschitz continuous derivative, and it is invariant under translations (`IsRegularTest`).
-/

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ}

/-- A test function for the evolution with a Lipschitz continuous derivative; `B` bounds the function and its derivative, and `L` is the Lipschitz constant. -/
public structure IsRegularTest (F : (Fin m → Space) → ℝ) (B L : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  bound : ∀ z, |F z| ≤ B
  bound_deriv : ∀ z, ‖fderiv ℝ F z‖ ≤ B
  lip_nonneg : 0 ≤ L
  lipschitz : ∀ z z', ‖fderiv ℝ F z - fderiv ℝ F z'‖ ≤ L * ‖z - z'‖
  translate : ∀ (z : Fin m → Space) (c : Space), F (fun i => z i + c) = F z

public theorem IsRegularTest.nonneg {F : (Fin m → Space) → ℝ} {B L : ℝ} (h : IsRegularTest F B L) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0)

section

variable {a : Fin m → Space} {q : Fin m → Space → ℝ}

private theorem contDiff_prodTest (hq : ∀ i, IsUnitTest (a i) (q i)) : ContDiff ℝ 2 fun y : Fin m → Space => ∏ i, q i (y i) :=
  contDiff_prod fun i _ => (hq i).contDiff.comp (contDiff_apply ℝ Space i)

private theorem prodTest_eq_zero (hq : ∀ i, IsUnitTest (a i) (q i)) {y : Fin m → Space} (hy : y ∉ Metric.closedBall a 1) : ∏ i, q i (y i) = 0 := by
  have h : ¬∀ i, dist (y i) (a i) ≤ 1 := fun h => hy ((dist_pi_le_iff zero_le_one).2 h)
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) ((hq i).eq_zero _ (by rwa [← dist_eq_norm]))

private theorem compact_prodTest (hq : ∀ i, IsUnitTest (a i) (q i)) : HasCompactSupport fun y : Fin m → Space => ∏ i, q i (y i) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a 1) fun y hy => by
    by_contra h
    exact hy (prodTest_eq_zero hq h)

private theorem deriv_prodTest_eq_zero (hq : ∀ i, IsUnitTest (a i) (q i)) {y : Fin m → Space} (i : Fin m) (hy : 1 < ‖y i - a i‖) :
    fderiv ℝ (fun y : Fin m → Space => ∏ i, q i (y i)) y = 0 := by
  have h1 : (fun y : Fin m → Space => ∏ i, q i (y i)) =ᶠ[nhds y] fun _ => 0 := by
    have : ∀ᶠ x in nhds y, 1 < ‖x i - a i‖ := (show Continuous fun x : Fin m → Space => ‖x i - a i‖ by fun_prop).continuousAt.eventually (eventually_gt_nhds hy)
    filter_upwards [this] with x hx using Finset.prod_eq_zero (Finset.mem_univ i) ((hq i).eq_zero _ hx)
  rw [h1.fderiv_eq]
  simp

end

/-- **The functions of the forms are test functions.** -/
public theorem exists_regular_tupleInt (hm : 1 ≤ m) {a : Fin m → Space} {q : Fin m → Space → ℝ} (hq : ∀ i, IsUnitTest (a i) (q i)) :
    ∃ B L : ℝ, IsRegularTest (tupleInt q) B L := by
  let j : Fin m := ⟨0, hm⟩
  let T : (Fin m → Space) → ℝ := fun y => ∏ i, q i (y i)
  have hT : ContDiff ℝ 2 T := contDiff_prodTest hq
  have hD : ContDiff ℝ 1 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hDc : HasCompactSupport (fderiv ℝ T) := (compact_prodTest hq).fderiv ℝ
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨Λ, hΛ⟩ := hD.lipschitzWith_of_hasCompactSupport hDc (by norm_num)
  -- the derivative vanishes unless the translation is close to `a_j - z_j`
  let I : Space → ℝ → Space → ℝ := fun x r => (Metric.closedBall x r).indicator fun _ => 1
  have hIi (x : Space) (r : ℝ) : Integrable (I x r) := (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have hI0 (x : Space) (r : ℝ) (y : Space) : 0 ≤ I x r y := Set.indicator_nonneg (fun _ _ => zero_le_one) y
  let V : ℝ := ∫ y, I 0 1 y
  have hV0 : 0 ≤ V := integral_nonneg (hI0 0 1)
  have hV (x : Space) : ∫ y, I x 1 y = V := by
    change _ = ∫ y, I 0 1 y
    rw [← integral_sub_right_eq_self (I 0 1) x]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [I]
    by_cases h : y ∈ Metric.closedBall x 1
    · have h' : y - x ∈ Metric.closedBall (0 : Space) 1 := by rwa [mem_closedBall_zero_iff, ← mem_closedBall_iff_norm]
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : y - x ∉ Metric.closedBall (0 : Space) 1 := by rwa [mem_closedBall_zero_iff, ← mem_closedBall_iff_norm]
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hz (z : Fin m → Space) (y : Space) : y ∉ Metric.closedBall (a j - z j) 1 → fderiv ℝ T (fun i => y + z i) = 0 := fun h => by
    refine deriv_prodTest_eq_zero hq j (lt_of_not_ge fun hle => h ?_)
    rw [mem_closedBall_iff_norm]
    rwa [sub_sub_eq_add_sub]
  have hbd (z : Fin m → Space) (y : Space) : ‖fderiv ℝ T fun i => y + z i‖ ≤ C * I (a j - z j) 1 y := by
    by_cases h : y ∈ Metric.closedBall (a j - z j) 1
    · simp only [I, Set.indicator_of_mem h, mul_one]
      exact hC _
    · rw [hz z y h, norm_zero]
      exact mul_nonneg hC0 (hI0 _ _ _)
  have hcont : Continuous fun p : (Fin m → Space) × Space => fderiv ℝ T fun i => p.2 + p.1 i := hD.continuous.comp (by fun_prop)
  have hint (z : Fin m → Space) : Integrable fun y => fderiv ℝ T fun i => y + z i :=
    ((hIi _ _).const_mul C).mono' (hcont.comp (Continuous.prodMk_right z)).aestronglyMeasurable (Filter.Eventually.of_forall (hbd z))
  let G : (Fin m → Space) → ((Fin m → Space) →L[ℝ] ℝ) := fun z => ∫ y, fderiv ℝ T fun i => y + z i
  have hG (z : Fin m → Space) : HasFDerivAt (tupleInt q) (G z) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z y => T fun i => y + z i) (F' := fun z y => fderiv ℝ T fun i => y + z i)
      (bound := fun y => C * I (a j - z j) 2 y) (Metric.ball_mem_nhds z one_pos) (Filter.Eventually.of_forall fun x => ?_) ((isTuple_unitTest hq j).integrable_point z) (hint z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y x hx => ?_) ((hIi _ _).const_mul C) (Filter.Eventually.of_forall fun y x _ => ?_)
    · exact (hT.continuous.comp (by fun_prop)).aestronglyMeasurable
    · by_cases h : y ∈ Metric.closedBall (a j - z j) 2
      · simp only [I, Set.indicator_of_mem h, mul_one]
        exact hC _
      · have h1 : y ∉ Metric.closedBall (a j - x j) 1 := fun h1 => h (by
          rw [mem_closedBall_iff_norm] at h1 ⊢
          have h2 := norm_sub_le_norm_sub_add_norm_sub y (a j - x j) (a j - z j)
          rw [sub_sub_sub_cancel_left, norm_sub_rev (z j)] at h2
          have h3 := (norm_le_pi_norm (x - z) j).trans (mem_ball_iff_norm.1 hx).le
          rw [Pi.sub_apply] at h3
          linarith only [h1, h2, h3])
        rw [hz x y h1, norm_zero]
        exact mul_nonneg hC0 (hI0 _ _ _)
    · have h1 : HasFDerivAt (fun x : Fin m → Space => fun i => y + x i) (ContinuousLinearMap.id ℝ (Fin m → Space)) x := (hasFDerivAt_id x).const_add fun _ => y
      exact ((hT.differentiable (by norm_num)).differentiableAt (x := fun i => y + x i)).hasFDerivAt.comp x h1
  have hfd : fderiv ℝ (tupleInt q) = G := funext fun z => (hG z).fderiv
  have hGb (z : Fin m → Space) : ‖G z‖ ≤ C * V := by
    refine (norm_integral_le_of_norm_le ((hIi _ _).const_mul C) (Filter.Eventually.of_forall (hbd z))).trans_eq ?_
    rw [integral_const_mul, hV]
  have hGl (z z' : Fin m → Space) : ‖G z - G z'‖ ≤ Λ * (2 * V) * ‖z - z'‖ := by
    have h1 (y : Space) : ‖(fderiv ℝ T fun i => y + z i) - fderiv ℝ T fun i => y + z' i‖ ≤ Λ * ‖z - z'‖ * (I (a j - z j) 1 y + I (a j - z' j) 1 y) := by
      have hL0 : 0 ≤ Λ * ‖z - z'‖ := mul_nonneg Λ.2 (norm_nonneg _)
      by_cases h : y ∈ Metric.closedBall (a j - z j) 1 ∨ y ∈ Metric.closedBall (a j - z' j) 1
      · have h2 : 1 ≤ I (a j - z j) 1 y + I (a j - z' j) 1 y := by
          rcases h with h | h
          · have : I (a j - z j) 1 y = 1 := Set.indicator_of_mem h _
            linarith only [this, hI0 (a j - z' j) 1 y]
          · have : I (a j - z' j) 1 y = 1 := Set.indicator_of_mem h _
            linarith only [this, hI0 (a j - z j) 1 y]
        refine (hΛ.norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h2 hL0))
        rw [mul_one, show ((fun i => y + z i) - fun i => y + z' i) = z - z' from funext fun i => add_sub_add_left_eq_sub _ _ _]
      · obtain ⟨h2, h3⟩ := not_or.1 h
        rw [hz z y h2, hz z' y h3, sub_zero, norm_zero]
        exact mul_nonneg hL0 (add_nonneg (hI0 _ _ _) (hI0 _ _ _))
    simp only [G]
    rw [← integral_sub (hint z) (hint z')]
    refine (norm_integral_le_of_norm_le (((hIi _ _).add (hIi _ _)).const_mul _) (Filter.Eventually.of_forall h1)).trans_eq ?_
    rw [integral_const_mul, integral_add' (hIi _ _) (hIi _ _), hV, hV]
    ring
  have hGc : Continuous G := (LipschitzWith.of_dist_le_mul (K := Λ * (2 * V.toNNReal)) fun z z' => by
    rw [dist_eq_norm, dist_eq_norm]
    simpa [Real.coe_toNNReal _ hV0] using hGl z z').continuous
  let B₀ : ℝ := 1 ^ m * ∫ y, |q j y|
  have hB₀ : 0 ≤ B₀ := mul_nonneg (pow_nonneg zero_le_one _) (integral_nonneg fun _ => abs_nonneg _)
  refine ⟨B₀ + C * V, Λ * (2 * V), ?_, fun z => ?_, fun z => ?_, mul_nonneg Λ.2 (mul_nonneg zero_le_two hV0), fun z z' => ?_, fun z c => ?_⟩
  · rw [contDiff_one_iff_fderiv, hfd]
    exact ⟨fun z => (hG z).differentiableAt, hGc⟩
  · exact ((isTuple_unitTest hq j).abs_tupleInt_le z).trans (le_add_of_nonneg_right (mul_nonneg hC0 hV0))
  · rw [hfd]
    exact (hGb z).trans (le_add_of_nonneg_left hB₀)
  · rw [hfd]
    exact hGl z z'
  · unfold tupleInt
    rw [← integral_add_right_eq_self (fun y => ∏ i, q i (y + z i)) c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => Finset.prod_congr rfl fun i _ => ?_)
    dsimp only
    congr 1
    abel

end Phi44Eps.Proofs.KernelEvolution
