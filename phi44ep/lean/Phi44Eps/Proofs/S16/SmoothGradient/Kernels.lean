module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Mobility.Form
import Phi44Eps.Proofs.S16.Mobility.Kernel
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.Slopes.Length
import Phi44Eps.Proofs.S16.SmoothGradient.Form

/-!
# The quadratic form `(θΣ_s)⁻¹ + G_s(h)` at smoothed functions

Paper `paper/phi44eps.tex`, lines 6234–6240. For `s ≥ 2s₀` and `v = K_s^{1/2}u` the form is at most `(2θ⁻¹ + χ_s)|u|²` (`form_smooth_le`): `K_s ≤ 2Σ_s`, the entries satisfy `0 ≤ G_s(h) ≤ G_s`, and the norm of
the convolution operator `G_s` is at most its row sum. For `u = δ_x` it is at most `θ⁻¹(K_sΣ_s⁻¹)(0) + (K_s^{1/2}G_sK_s^{1/2})(x,x)` (`form_single_le`).
-/

public section

open Finset
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.SmoothGrad

open MobilityBounds

variable {M : ObsModel}

theorem smooth_transpose (M : ObsModel) (s : ℝ) : (M.smooth s)ᵀ = M.smooth s := by
  have h : (heat M.N (s ^ 2 / 2)).PosSemidef := posSemidef_heat (by positivity)
  simpa [heat_half] using h.isHermitian.eq

/-- `K_s^{1/2}` is symmetric. -/
theorem smooth_dotProduct (M : ObsModel) (s : ℝ) (v w : M.Fld) : (M.smooth s *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M.smooth s *ᵥ w) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, smooth_transpose]

theorem smooth_nonneg (M : ObsModel) (s : ℝ) (x y : TorusSite M.N) : 0 ≤ M.smooth s x y := heat_nonneg (N := M.N) (by positivity) x y

private theorem smooth_mul_smooth (M : ObsModel) (s : ℝ) : M.smooth s * M.smooth s = smoothMatrix M.N s := by
  rw [← heat_half, heat_mul, add_halves, heat_sq]

private theorem conj_form (s : ℝ) (B : M.Mat) (u : M.Fld) : (M.smooth s *ᵥ u) ⬝ᵥ (B *ᵥ (M.smooth s *ᵥ u)) = u ⬝ᵥ ((M.smooth s * B * M.smooth s) *ᵥ u) := by
  rw [smooth_dotProduct, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem isUnit_mobility (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) : (M.mobility (.ofReal s)).PosDef :=
  (obsMobilityKernel M hM _ ((ENNReal.ofReal_lt_ofReal_iff (hM.s₀_pos.trans hs)).2 hs)).1

/-- `K_s^{1/2}(θΣ_s)⁻¹K_s^{1/2} = θ⁻¹K_sΣ_s⁻¹`. -/
private theorem smooth_inv_smooth (hM : M.IsAdmissible) {s : ℝ} (hs : M.s₀ < s) :
    M.smooth s * (M.θ • M.mobility (.ofReal s))⁻¹ * M.smooth s = M.θ⁻¹ • (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) := by
  have hu := ObsLaws.isUnit_det (isUnit_mobility hM hs)
  have h1 := ObsLaws.inv_smul_smul hu (inv_ne_zero (ObsLaws.θ_pos hM).ne')
  rw [inv_inv] at h1
  have c : Commute (M.mobility (.ofReal s))⁻¹ (M.smooth s) := ObsLaws.commute_inv hu ((isConv_mobility M _).commute (isConv_heat (s ^ 2 / 2)))
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, c.eq, ← Matrix.mul_assoc, smooth_mul_smooth]

/-- `K_sΣ_s⁻¹ ≤ 2` for `s ≥ 2s₀`. -/
private theorem smoothMatrix_mul_inv_form (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) (u : M.Fld) :
    u ⬝ᵥ ((smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) *ᵥ u) ≤ 2 * (u ⬝ᵥ u) := by
  have h0 := hM.s₀_pos
  have hS := isUnit_mobility hM (show M.s₀ < s by linarith)
  have hu := ObsLaws.isUnit_det hS
  have c1 : Commute (M.mobility (.ofReal s))⁻¹ (smoothMatrix M.N s) := ObsLaws.commute_inv hu ((isConv_mobility M _).commute (isConv_heat (s ^ 2)))
  have c2 : Commute (M.mobility (.ofReal s))⁻¹ (M.mobility (.ofReal s)) := ObsLaws.commute_inv hu (Commute.refl _)
  have h1 := ObsLaws.posSemidef_mul_of_commute (Matrix.le_iff.1 (Mobility.smoothMatrix_le_two_mobility hM hs)) hS.inv.posSemidef ((c2.symm.smul_left (2 : ℝ)).sub_left c1.symm)
  have h2 := h1.dotProduct_mulVec_nonneg u
  rw [star_trivial, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ hu, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
    sub_nonneg] at h2
  exact h2

/-- Entries `0 ≤ A ≤ B` give an inequality of the forms at absolute values. -/
private theorem form_le_abs {X : Type*} [Fintype X] {A B : Matrix X X ℝ} (hA : ∀ x y, 0 ≤ A x y ∧ A x y ≤ B x y) (v : X → ℝ) : v ⬝ᵥ (A *ᵥ v) ≤ (fun x => |v x|) ⬝ᵥ (B *ᵥ fun x => |v x|) := by
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  calc v x * (A x y * v y) ≤ |v x * (A x y * v y)| := le_abs_self _
    _ = |v x| * (A x y * |v y|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hA x y).1]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hA x y).2 (abs_nonneg _)) (abs_nonneg _)

theorem chi_nonneg (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) : 0 ≤ M.chi (.ofReal s) :=
  sum_nonneg fun x _ => (covAt_bounds hM hs 0 x 0).1

/-- The norm of `G_s(h)` is at most `χ_s`. -/
private theorem covAt_form_le (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (h v : M.Fld) : v ⬝ᵥ (M.covAt (.ofReal s) h *ᵥ v) ≤ M.chi (.ofReal s) * (v ⬝ᵥ v) := by
  refine (form_le_abs (covAt_bounds hM hs h) v).trans ?_
  have hsymm : (M.cov (.ofReal s)).IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, star_trivial]
    exact ProbabilityTheory.covariance_comm _ _
  have h1 : M.cov (.ofReal s) ≤ M.chi (.ofReal s) • (1 : M.Mat) :=
    (isConv_cov M _).le_smul_one hsymm (sum_le_sum fun x _ => (abs_of_nonneg (covAt_bounds hM hs 0 x 0).1).le)
  have h2 := (Matrix.le_iff.1 h1).dotProduct_mulVec_nonneg fun x => |v x|
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul, sub_nonneg] at h2
  refine h2.trans_eq ?_
  simp only [dotProduct, abs_mul_abs_self]

/-- The form is at most `(2θ⁻¹ + χ_s)|u|²` at `K_s^{1/2}u`, for `s ≥ 2s₀` (line 6237). -/
theorem form_smooth_le (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) (h u : M.Fld) :
    (M.smooth s *ᵥ u) ⬝ᵥ (((M.θ • M.mobility (.ofReal s))⁻¹ + M.covAt (.ofReal s) h) *ᵥ (M.smooth s *ᵥ u)) ≤ (2 * M.θ⁻¹ + M.chi (.ofReal s)) * (u ⬝ᵥ u) := by
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have h1 : (M.smooth s *ᵥ u) ⬝ᵥ (M.smooth s *ᵥ u) ≤ u ⬝ᵥ u := by
    have h2 := (Matrix.le_iff.1 (Mobility.smoothMatrix_le_one (N := M.N) s)).dotProduct_mulVec_nonneg u
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, sub_nonneg] at h2
    rwa [smooth_dotProduct, Matrix.mulVec_mulVec, smooth_mul_smooth]
  rw [Matrix.add_mulVec, dotProduct_add, conj_form, smooth_inv_smooth hM (by linarith), Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left (smoothMatrix_mul_inv_form hM hs u) (inv_nonneg.2 (ObsLaws.θ_pos hM).le)
  have h4 := (covAt_form_le hM hs0 h (M.smooth s *ᵥ u)).trans (mul_le_mul_of_nonneg_left h1 (chi_nonneg hM hs0))
  linarith

/-- The form at `K_s^{1/2}δ_x` (line 6239). -/
theorem form_single_le (hM : M.IsAdmissible) {s : ℝ} (hs : 2 * M.s₀ ≤ s) (h : M.Fld) (x : TorusSite M.N) :
    (M.smooth s *ᵥ Pi.single x 1) ⬝ᵥ (((M.θ • M.mobility (.ofReal s))⁻¹ + M.covAt (.ofReal s) h) *ᵥ (M.smooth s *ᵥ Pi.single x 1)) ≤
      M.θ⁻¹ * (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) 0 0 + (M.smooth s * M.cov (.ofReal s) * M.smooth s) x x := by
  have h0 := hM.s₀_pos
  have hs0 : 0 < s := by linarith
  have hinv : IsConv (M.mobility (.ofReal s))⁻¹ := .of_translate fun a y z => by
    have h1 : (M.mobility (.ofReal s)).submatrix (Equiv.addRight a) (Equiv.addRight a) = M.mobility (.ofReal s) := by
      ext y z
      exact (isConv_mobility M _).translate a y z
    have h2 := Matrix.inv_submatrix_equiv (M.mobility (.ofReal s)) (Equiv.addRight a) (Equiv.addRight a)
    rw [h1] at h2
    exact (congrFun (congrFun h2 y) z).symm
  have hdiag : (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) x x = (smoothMatrix M.N s * (M.mobility (.ofReal s))⁻¹) 0 0 := by
    have h1 := ((isConv_heat (N := M.N) (s ^ 2)).mul hinv) x x
    rw [sub_self] at h1
    exact h1
  have e (B : M.Mat) : (Pi.single x 1 : M.Fld) ⬝ᵥ (B *ᵥ Pi.single x 1) = B x x := by rw [single_one_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Matrix.add_mulVec, dotProduct_add, conj_form, conj_form, smooth_inv_smooth hM (by linarith), e, e, Matrix.smul_apply, smul_eq_mul, hdiag]
  refine add_le_add le_rfl ?_
  simp only [Matrix.mul_apply]
  exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (covAt_bounds hM hs0 h z y).2 (smooth_nonneg M s x z)) (smooth_nonneg M s y x)

/-- `d_R⁻¹ = Γ(1-α/2) R^α` is comparable to `R^α`. -/
theorem exists_d_inv_bounds : ∃ m : ℝ, 0 < m ∧ ∃ C : ℝ, 0 < C ∧ ∀ M : ObsModel, M.IsAdmissible → ∀ R : ℝ, 0 < R → m * R ^ M.α ≤ (M.d R)⁻¹ ∧ (M.d R)⁻¹ ≤ C * R ^ M.α := by
  obtain ⟨m, hm, C, hC, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨m, hm, C, hC, fun M hM R hR => ?_⟩
  obtain ⟨h1, h2⟩ := h (1 - alphaExp M.ε / 2) ⟨by unfold alphaExp; linarith [hM.ε_le], by unfold alphaExp; linarith [hM.ε_nonneg]⟩
  have e : (M.d R)⁻¹ = Real.Gamma (1 - alphaExp M.ε / 2) * R ^ M.α := by
    change (R ^ (-M.α) / Real.Gamma (1 - alphaExp M.ε / 2))⁻¹ = _
    rw [inv_div, Real.rpow_neg hR.le, div_inv_eq_mul]
  have h3 := Real.rpow_nonneg hR.le M.α
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right h1 h3, mul_le_mul_of_nonneg_right h2 h3⟩

/-- `θ⁻¹ ≤ C R^α` for `R ≥ s₀`. -/
theorem inv_θ_le {C : ℝ} (hC : 0 < C) (h : ∀ R : ℝ, 0 < R → (M.d R)⁻¹ ≤ C * R ^ M.α) (hM : M.IsAdmissible) {R : ℝ} (hR : M.s₀ ≤ R) : M.θ⁻¹ ≤ C * R ^ M.α :=
  (h _ hM.s₀_pos).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.s₀_pos.le hR (ObsSlopes.α_pos hM).le) hC.le)

end Phi44Eps.Proofs.SmoothGrad
