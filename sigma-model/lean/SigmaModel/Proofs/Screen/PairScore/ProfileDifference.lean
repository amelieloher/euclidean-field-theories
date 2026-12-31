module

public import SigmaModel.Proofs.Cluster.Profile.Profile
public import Mathlib.Analysis.Calculus.MeanValue

/-! First and mixed differences of annular profiles, L5866–L5867 and L5956. -/

public section

namespace SigmaModel.ScreenPairScore

open Metric

/-- The first difference of a smooth field on a ball. -/
theorem first_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p e : E} {R M : ℝ}
    (hs : Differentiable ℝ F) (hR : 0 ≤ R) (he : ‖e‖ ≤ R)
    (hM : ∀ x ∈ closedBall p R, ‖fderiv ℝ F x‖ ≤ M) :
    |F (p + e) - F p| ≤ M * ‖e‖ := by
  have hp : p ∈ closedBall p R := mem_closedBall_self hR
  have hpe : p + e ∈ closedBall p R := by
    simpa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] using he
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using
    (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hs x) hM hp hpe

/-- A mixed difference gains one factor for each displacement. -/
theorem mixed_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p e a : E} {R M : ℝ}
    (hs : ContDiff ℝ 2 F) (he : ‖e‖ + ‖a‖ ≤ R)
    (hM : ∀ x ∈ closedBall p R, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M) :
    |(F (p + e) - F (p + e - a)) - (F p - F (p - a))| ≤ M * ‖a‖ * ‖e‖ := by
  let G (x : E) := F x - F (x - a)
  have hF := hs.differentiable (by norm_num)
  have hd : Differentiable ℝ G := hF.sub (hF.comp (differentiable_id.sub_const a))
  have hD (x : E) : fderiv ℝ G x = fderiv ℝ F x - fderiv ℝ F (x - a) := by
    unfold G
    have hh := (hF (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
    simp only [ContinuousLinearMap.comp_id] at hh
    exact ((hF x).hasFDerivAt.sub hh).fderiv
  have hDcont : Differentiable ℝ (fderiv ℝ F) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDbd (x : E) (hx : x ∈ closedBall p ‖e‖) : ‖fderiv ℝ G x‖ ≤ M * ‖a‖ := by
    have hx' : x ∈ closedBall p R := closedBall_subset_closedBall (by linarith [norm_nonneg a]) hx
    have hxa : x - a ∈ closedBall p R := by
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hx
      have heq : x - a - p = (x - p) + (-a) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
    have h := (convex_closedBall p R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDcont z) hM hxa hx'
    rw [hD]
    simpa using h
  exact first_difference hd (norm_nonneg _) le_rfl hDbd

/-- The profile derivative bounds yield first and mixed differences on a ball
whose radius is at most half the distance of its centre to zero. -/
theorem annular_difference {F : Amb 2 → ℝ} (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    {M l R : ℝ} (hl : 0 < l) (hM : 0 ≤ M) (hR : 0 < R)
    (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ z, 0 < ‖z‖ →
      ‖iteratedFDeriv ℝ j F z‖ ≤ M / (l * ‖z‖ ^ j))
    {p e a : Amb 2} (hp : R ≤ ‖p‖) (he : ‖e‖ ≤ 1)
    (ha : 2 * (1 + ‖a‖) ≤ R) :
    |F (p + e) - F p| ≤ 2 * M / (l * R) ∧
    |(F (p + e) - F (p + e - a)) - (F p - F (p - a))| ≤
      4 * M * ‖a‖ / (l * R ^ 2) := by
  have hlow (z : Amb 2) (hz : z ∈ closedBall p (1 + ‖a‖)) : R / 2 ≤ ‖z‖ := by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith [norm_sub_norm_le p z, norm_sub_rev p z]
  have hpos (z : Amb 2) (hz : z ∈ closedBall p (1 + ‖a‖)) : 0 < ‖z‖ :=
    (by positivity : 0 < R/2).trans_le (hlow z hz)
  have hb (z : Amb 2) (hz : z ∈ closedBall p (1 + ‖a‖)) :
      ‖fderiv ℝ F z‖ ≤ 2 * M / (l * R) := by
    have h := hjet 1 (by decide) (by decide) z (hpos z hz)
    rw [norm_iteratedFDeriv_one, pow_one] at h
    refine h.trans ?_
    rw [show 2 * M / (l * R) = M / (l * (R/2)) by ring]
    gcongr
    exact hlow z hz
  have hb' (z : Amb 2) (hz : z ∈ closedBall p (1 + ‖a‖)) :
      ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ 4 * M / (l * R ^ 2) := by
    have h := hjet 2 (by decide) (by decide) z (hpos z hz)
    have he := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := z) (n := 1)
    rw [norm_iteratedFDeriv_one] at he
    rw [he]
    refine h.trans ?_
    rw [show 4 * M / (l * R^2) = M / (l * (R/2)^2) by ring]
    gcongr
    exact hlow z hz
  have h1 := first_difference (hF.differentiable (by simp)) (by positivity : 0 ≤ 1+‖a‖)
    (show ‖e‖ ≤ 1+‖a‖ by linarith [norm_nonneg a]) hb
  have h2 := mixed_difference (hF.of_le (by simp))
    (show ‖e‖ + ‖a‖ ≤ 1+‖a‖ by linarith) hb'
  refine ⟨h1.trans (mul_le_of_le_one_right (by positivity) he), h2.trans ?_⟩
  calc
    _ ≤ (4 * M / (l * R^2)) * ‖a‖ := mul_le_of_le_one_right (by positivity) he
    _ = _ := by ring

end SigmaModel.ScreenPairScore
