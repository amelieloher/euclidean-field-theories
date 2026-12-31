module

public import SigmaModel.Statements.Geom.ShortRotation

/-! SpinChordProjection, P2:L5605–5609 and P2:L5656.
-/

public section

namespace SigmaModel

theorem SpinChordProjection.proof : SpinChordProjection.Stmt := by
  intro n u v
  have hu : ‖(u : Amb n)‖ = 1 := by simp
  have hv : ‖(v : Amb n)‖ = 1 := by simp
  have hd : dist u v ^ 2 = 2 - 2 * inner ℝ (u : Amb n) (v : Amb n) := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, hu, hv]; ring
  refine ⟨fun r s hr hs => ?_, ?_⟩
  · rw [hd, norm_sub_sq_real, norm_smul, norm_smul, hu, hv, inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
    simp only [conj_trivial]
    ring
  · intro e
    set c := inner ℝ (u : Amb n) (v : Amb n) with hc
    have he : ‖e‖ ^ 2 = 2 - 2 * c := by
      rw [show e = (u : Amb n) - (v : Amb n) from rfl, norm_sub_sq_real, hu, hv]; ring
    have hve : inner ℝ e (v : Amb n) = c - 1 := by
      rw [show e = (u : Amb n) - (v : Amb n) from rfl, inner_sub_left,
        real_inner_self_eq_norm_sq, hv]; ring
    have hp : ‖Bg.spinProj v e‖ ^ 2 = ‖e‖ ^ 2 - (c - 1) ^ 2 := by
      rw [Bg.spinProj, norm_sub_sq_real, inner_smul_right, real_inner_comm e, hve, norm_smul, hv,
        Real.norm_eq_abs, mul_one, sq_abs]; ring
    have h1 : ‖Bg.spinProj v e‖ ^ 2 = ‖e‖ ^ 2 * (1 - ‖e‖ ^ 2 / 4) := by rw [hp, he]; ring
    have h0 := norm_nonneg e
    have h2 := norm_nonneg (Bg.spinProj v e)
    by_contra! hcon
    rcases le_or_gt 1 ‖e‖ with h | h
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 (one_le_pow₀ (n := 2) h))]
    · have h3 : 2 * ‖Bg.spinProj v e‖ < ‖e‖ := by linarith [pow_nonneg h0 3]
      have h4 : 0 < ‖e‖ := by linarith
      have h5 : ‖e‖ ^ 2 < 1 := by nlinarith
      have h6 : 0 < ‖e‖ ^ 2 := by positivity
      nlinarith

end SigmaModel
