module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.MobilityBounds.Bounds
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.MobilityBounds.Setting
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels

/-!
# A smoothed gradient is bounded by the variance

Paper `paper/phi44eps.tex`, e.obs.smoothx (line 6240) and lines 6230–6239. The target is `smoothGradientBound`. With `p = K_s^{1/2}∂E_{s,h}[F]` the inequality `⟨K_s^{1/2}u, ∂E_{s,h}[F]⟩² ≤ q(u) Var_{s,h}(F)` is used for
`u = p`, where `q(p) ≤ (2θ⁻¹ + χ_s)|p|²`, and for `u = δ_x`, where `q(δ_x) ≤ C s^{α-3}` by Lemma 16.1(i) and (e.obs.heat).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

namespace SmoothGrad

open MobilityBounds

variable {M : ObsModel}

/-- The bound of line 6230, without constants. -/
private theorem sqNorm_smooth_meanGradPair_le (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) (h : M.Fld) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal s) h)) :
    sqNorm (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal s)) * Var[F; M.fieldEtaLaw (.ofReal s) h] := by
  have h0 := hM.s₀_pos
  have hV : 0 ≤ Var[F; M.fieldEtaLaw (.ofReal s) h] := variance_nonneg _ _
  have hq : 0 ≤ 2 * M.θ⁻¹ + M.chi (.ofReal s) :=
    add_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 (ObsLaws.θ_pos hM).le)) (chi_nonneg hM (by linarith))
  set p := M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h with hp
  have e : p ⬝ᵥ p = sqNorm p := sum_congr rfl fun x _ => (sq (p x)).symm
  have h1 := (sq_meanGradPair_le hM (show M.s₀ < s by linarith) h hF (M.smooth s *ᵥ p)).trans (mul_le_mul_of_nonneg_right (form_smooth_le hM hs h p) hV)
  rw [smooth_dotProduct, ← hp, e] at h1
  have h2 : 0 ≤ sqNorm p := sum_nonneg fun x _ => sq_nonneg _
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3]
    exact mul_nonneg hq hV
  · refine le_of_mul_le_mul_right ?_ h3
    linarith

/-- `χ_s ≤ C s^α` and `K_s^{1/2}G_s ≤ C s^{α-3}`, from (e.obs.mass) and (e.obs.heat). -/
private theorem covariance_bounds : ForObsSettings fun _ C M _ Rmax => ∀ s : ℝ, M.s₀ ≤ s → s ≤ Rmax →
    M.chi (.ofReal s) ≤ C * s ^ M.α ∧ ∀ x, (M.smooth s * M.cov (.ofReal s)) x 0 ≤ C * s ^ (M.α - 3) := by
  refine forObsSettings_of obsMass obsHeatDecay fun c₁ G H hc hc1 hG hH => ⟨G + H, by positivity, fun M _ Rmax hM hs2 _ hmass hheat s hs hsR => ?_⟩
  have hs0 : 0 < s := hM.s₀_pos.trans_le hs
  obtain ⟨-, hG0, hG1⟩ := hmass s hs hsR
  refine ⟨?_, fun x => ?_⟩
  · have h1 : M.chi (.ofReal s) ≤ G * s ^ M.α := (sum_le_sum fun x _ => le_mul_of_one_le_right (hG0 x) (Real.one_le_exp (by have := FiniteSet.torusNorm_nonneg x; positivity))).trans hG1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hs0.le _))
  · obtain ⟨a1, a2, a3, a4⟩ := hheat s hs hsR x
    have hw : decayWeight (4 * c₁) s x ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := FiniteSet.torusNorm_nonneg x; positivity))
    have h3 : 0 < s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hs0 _
    have hα : 0 < s ^ M.α := Real.rpow_pos_of_pos hs0 _
    have h1 : s ^ (-M.α) * (M.smooth s * M.cov (.ofReal s)) x 0 ≤ H * s ^ (-3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hw (show 0 ≤ H * s ^ (-3 : ℝ) by positivity)
      linarith
    rw [Real.rpow_neg hs0.le, inv_mul_le_iff₀ hα] at h1
    have h4 : s ^ (M.α - 3) = s ^ M.α * s ^ (-3 : ℝ) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
    rw [h4]
    have h5 : 0 < G * (s ^ M.α * s ^ (-3 : ℝ)) := by positivity
    linarith

/-- `K_s^{1/2}G_sK_s^{1/2} ≤ D` if `K_s^{1/2}G_s ≤ D`, since `K_s^{1/2}` has the mass one. -/
private theorem conj_cov_le {s D : ℝ} (hD : ∀ x, (M.smooth s * M.cov (.ofReal s)) x 0 ≤ D) (x : TorusSite M.N) : (M.smooth s * M.cov (.ofReal s) * M.smooth s) x x ≤ D := by
  have hconv : IsConv (M.smooth s * M.cov (.ofReal s)) := (isConv_heat (N := M.N) (s ^ 2 / 2)).mul (isConv_cov M _)
  have h1 : ∑ y, M.smooth s y x = 1 := (Equiv.sum_comp (Equiv.subRight x) (torusHeatKernel M.N (s ^ 2 / 2))).trans (Kernels.sum_torusHeatKernel M.N _)
  calc (M.smooth s * M.cov (.ofReal s) * M.smooth s) x x = ∑ y, (M.smooth s * M.cov (.ofReal s)) x y * M.smooth s y x := Matrix.mul_apply
    _ ≤ ∑ y, D * M.smooth s y x := sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by rw [hconv]; exact hD _) (smooth_nonneg M s y x)
    _ = D := by rw [← mul_sum, h1, mul_one]

end SmoothGrad

open SmoothGrad MobilityBounds

/-- **A smoothed gradient is bounded by the variance** (`Phi44Eps.SmoothGradientBound.Stmt`, e.obs.smoothx, line 6240). -/
theorem smoothGradientBound : Phi44Eps.SmoothGradientBound.Stmt := by
  refine ⟨?_, fun M hM s h hs F hF => sqNorm_smooth_meanGradPair_le hM hs h hF⟩
  obtain ⟨_, _, A, hA, hd⟩ := exists_d_inv_bounds
  refine forObsSettings_of covariance_bounds obsMobilityBounds fun c₁ G B _ _ hG hB => ⟨2 * A + G + A * B, by positivity, fun M _ Rmax hM _ _ hcov hmob s h hs hsR F hF => ?_⟩
  have h0 := hM.s₀_pos
  have hs1 : M.s₀ ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hV : 0 ≤ Var[F; M.fieldEtaLaw (.ofReal s) h] := variance_nonneg _ _
  have hα : 0 < s ^ M.α := Real.rpow_pos_of_pos hs0 _
  have h3 : 0 < s ^ (-3 : ℝ) := Real.rpow_pos_of_pos hs0 _
  have hα3 : s ^ (M.α - 3) = s ^ M.α * s ^ (-3 : ℝ) := by rw [← Real.rpow_add hs0, sub_eq_add_neg]
  have hθ : M.θ⁻¹ ≤ A * s ^ M.α := inv_θ_le hA (fun R hR => (hd M hM R hR).2) hM hs1
  obtain ⟨hχ, hKG⟩ := hcov s hs1 hsR
  refine ⟨(sqNorm_smooth_meanGradPair_le hM hs h hF).trans (mul_le_mul_of_nonneg_right ?_ hV), fun x => ?_⟩
  · have := mul_pos (mul_pos hA hB) hα
    linarith
  · have e : (M.smooth s *ᵥ Pi.single x 1) ⬝ᵥ M.meanGradPair (.ofReal s) F h = (M.smooth s *ᵥ M.meanGradPair (.ofReal s) F h) x := by
      rw [smooth_dotProduct, single_one_dotProduct]
    rw [← e]
    refine (sq_meanGradPair_le hM (by linarith) h hF _).trans (mul_le_mul_of_nonneg_right ((form_single_le hM hs h x).trans ?_) hV)
    have h1 : M.θ⁻¹ * (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) 0 0 ≤ A * s ^ M.α * (B * s ^ (-3 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (hmob.2.2 s hs hsR) (inv_nonneg.2 (ObsLaws.θ_pos hM).le)).trans (mul_le_mul_of_nonneg_right hθ (by positivity))
    have h2 := conj_cov_le hKG x
    rw [hα3] at h2 ⊢
    have h4 : 0 < A * (s ^ M.α * s ^ (-3 : ℝ)) := by positivity
    linarith

end Phi44Eps.Proofs
