module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Form
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Form
import Phi44Eps.Proofs.S16.SmoothGradient.Kernels

/-!
# Quadratic forms for the cost

Paper `paper/phi44eps.tex`, lines 6234–6240 and 6505. The norm of `G_s(h)` is at most `χ_s` (`covAt_form_le`). For `2s₀ ≤ r ≤ t` the form `(θΣ_t)⁻¹ + G_t(q)` at `K_r^{1/2}u` is at most `(2θ⁻¹ + χ_t)|u|²`
(`form_smooth_le`), since `K_r ≤ 2Σ_r ≤ 2Σ_t`. So `|K_r^{1/2}∂E_{t,q}[F]|² ≤ (2θ⁻¹ + χ_t) Var_{t,q}(F)`, a bound that is uniform in the lengths `t` of an interval (`sqNorm_smooth_meanGradPair_le`).
The proofs follow those of `S16/SmoothGradient/Kernels` for `t = r`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.CostBounds

open MobilityBounds

variable {M : ObsModel}

/-- Entries `0 ≤ A ≤ B` give an inequality of the forms at absolute values. -/
private theorem form_le_abs {X : Type*} [Fintype X] {A B : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y ∧ A x y ≤ B x y) (v : X → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ (fun x => |v x|) ⬝ᵥ (B *ᵥ fun x => |v x|) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  calc v x * (A x y * v y) ≤ |v x * (A x y * v y)| := le_abs_self _
    _ = |v x| * (A x y * |v y|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hA x y).1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x y).2 (abs_nonneg _)) (abs_nonneg _)

/-- The norm of `G_s(h)` is at most `χ_s`. -/
theorem covAt_form_le (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (h v : M.Fld) : v ⬝ᵥ (M.covAt (.ofReal s) h *ᵥ v) ≤ M.chi (.ofReal s) * (v ⬝ᵥ v) := by
  refine (form_le_abs (SmoothGrad.covAt_bounds hM hs h) v).trans ?_
  have hsymm : (M.cov (.ofReal s)).IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact covariance_comm _ _
  have h1 : M.cov (.ofReal s) ≤ M.chi (.ofReal s) • (1 : M.Mat) :=
    (isConv_cov M _).le_smul_one hsymm (Finset.sum_le_sum fun x _ => (abs_of_nonneg (SmoothGrad.covAt_bounds hM hs 0 x 0).1).le)
  have h2 := (Matrix.le_iff.1 h1).dotProduct_mulVec_nonneg fun x => |v x|
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, sub_nonneg] at h2
  refine h2.trans_eq ?_
  simp only [dotProduct, abs_mul_abs_self]

/-- The form `(θΣ_t)⁻¹ + G_t(q)` at `K_r^{1/2}u`, for `2s₀ ≤ r ≤ t`. -/
private theorem form_smooth_le (hM : M.IsAdmissible) {r t : ℝ} (hr : 2 * M.s₀ ≤ r) (hrt : r ≤ t) (q u : M.Fld) :
    (M.smooth r *ᵥ u) ⬝ᵥ (((M.θ • M.mobility (.ofReal t))⁻¹ + M.covAt (.ofReal t) q) *ᵥ (M.smooth r *ᵥ u)) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal t)) * (u ⬝ᵥ u) := by
  have h0 := hM.s₀_pos
  have hθ := ObsLaws.θ_pos hM
  have ht0 : 0 < t := by linarith
  have hS := (obsMobilityKernel M hM _ ((ENNReal.ofReal_lt_ofReal_iff ht0).2 (show M.s₀ < t by linarith))).1
  have hu := ObsLaws.isUnit_det hS
  have hKK : M.smooth r * M.smooth r = smoothMatrix M.N r := by rw [← heat_half, heat_mul, add_halves, heat_sq]
  have e1 : (M.smooth r *ᵥ u) ⬝ᵥ (M.smooth r *ᵥ u) = u ⬝ᵥ (smoothMatrix M.N r *ᵥ u) := by rw [SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec, hKK]
  have h1 : (M.smooth r *ᵥ u) ⬝ᵥ (M.smooth r *ᵥ u) ≤ u ⬝ᵥ u := by
    have h2 := (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := M.N) r)).dotProduct_mulVec_nonneg u
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at h2
    rwa [e1]
  have c0 : Commute (M.mobility (.ofReal t))⁻¹ (M.smooth r) := ObsLaws.commute_inv hu ((isConv_mobility M _).commute (isConv_heat (r ^ 2 / 2)))
  have c1 : Commute (M.mobility (.ofReal t))⁻¹ (smoothMatrix M.N r) := ObsLaws.commute_inv hu ((isConv_mobility M _).commute (isConv_heat (r ^ 2)))
  have c2 : Commute (M.mobility (.ofReal t))⁻¹ (M.mobility (.ofReal t)) := ObsLaws.commute_inv hu (Commute.refl _)
  have e2 : (M.smooth r *ᵥ u) ⬝ᵥ ((M.θ • M.mobility (.ofReal t))⁻¹ *ᵥ (M.smooth r *ᵥ u)) = M.θ⁻¹ * (u ⬝ᵥ ((smoothMatrix M.N r * (M.mobility (.ofReal t))⁻¹) *ᵥ u)) := by
    have h3 := ObsLaws.inv_smul_smul hu (inv_ne_zero hθ.ne')
    rw [inv_inv] at h3
    rw [h3, SmoothGrad.smooth_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, c0.eq, ← Matrix.mul_assoc, hKK,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h4 : u ⬝ᵥ ((smoothMatrix M.N r * (M.mobility (.ofReal t))⁻¹) *ᵥ u) ≤ 2 * (u ⬝ᵥ u) := by
    obtain ⟨p1, p2, -⟩ := obsMobilityForm M hM r (.ofReal t) hr (ENNReal.ofReal_le_ofReal hrt)
    have h5 := (ObsLaws.posSemidef_mul_of_commute (Matrix.le_iff.1 (p1.trans p2)) hS.inv.posSemidef ((c2.symm.smul_left (2 : ℝ)).sub_left c1.symm)).dotProduct_mulVec_nonneg u
    rw [star_trivial, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hu, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      sub_nonneg] at h5
    exact h5
  rw [Matrix.add_mulVec, dotProduct_add, e2]
  have h6 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hθ.le)
  have h7 := (covAt_form_le hM ht0 q (M.smooth r *ᵥ u)).trans (mul_le_mul_of_nonneg_left h1 (SmoothGrad.chi_nonneg hM ht0))
  linarith

/-- `|K_r^{1/2}∂E_{t,q}[F]|² ≤ (2θ⁻¹ + χ_t) Var_{t,q}(F)` for `2s₀ ≤ r ≤ t`. -/
theorem sqNorm_smooth_meanGradPair_le (hM : M.IsAdmissible) {r t : ℝ} (hr : 2 * M.s₀ ≤ r) (hrt : r ≤ t) (q : M.Fld) {F : M.Fld × M.Fld → ℝ} (hF : MemLp F 2 (M.fieldEtaLaw (.ofReal t) q)) :
    sqNorm (M.smooth r *ᵥ M.meanGradPair (.ofReal t) F q) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal t)) * Var[F; M.fieldEtaLaw (.ofReal t) q] := by
  have h0 := hM.s₀_pos
  set g := M.smooth r *ᵥ M.meanGradPair (.ofReal t) F q with hg
  have e : sqNorm g = g ⬝ᵥ g := Finset.sum_congr rfl fun x _ => sq (g x)
  have h1 := SmoothGrad.sq_meanGradPair_le hM (show M.s₀ < t by linarith) q hF (M.smooth r *ᵥ g)
  rw [SmoothGrad.smooth_dotProduct, ← hg, ← e] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (form_smooth_le hM hr hrt q g) (variance_nonneg _ _))
  rw [← e] at h2
  have h3 : 0 ≤ sqNorm g := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4]
    exact mul_nonneg (add_nonneg (mul_nonneg zero_le_two (inv_nonneg.2 (ObsLaws.θ_pos hM).le)) (SmoothGrad.chi_nonneg hM (by linarith))) (variance_nonneg _ _)
  · refine le_of_mul_le_mul_right ?_ h4
    linarith

end Phi44Eps.Proofs.CostBounds
