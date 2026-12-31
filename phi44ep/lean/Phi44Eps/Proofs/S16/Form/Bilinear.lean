module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.Resolvent.Graph
import Phi44Eps.Proofs.Foundations.Semigroup.Resolvent
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart

/-!
# The response is a symmetric bilinear form

Paper `paper/phi44eps.tex`, line 6163. The target is `responseBilinear`. The class `f_b` of `X_b - E[X_b]` in `L²` is linear in `b`, and the slow part and its gradient are bounded linear images of `f_b`. The
response `⟨f_v, f_b - S f_b⟩` is symmetric since the resolvent `S` is, and `Γ_κ[b] = E[Y_b²] + κ⁻¹ 𝒟(U_b) ≥ 0`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix InnerProductSpace

namespace Phi44Eps.Proofs

namespace ObsForm

open ResolventForm
open Phi44Eps.Proofs.Semigroup (resolventCLM)

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `X_b - E[X_b]` is linear in `b`. -/
private theorem centred_linear (hM : M.IsAdmissible) (hb : M.IsBase R h) (b b' : M.Fld) (c c' : ℝ) (η : M.Fld) :
    M.centred R h (c • b + c' • b') η = c * M.centred R h b η + c' * M.centred R h b' η := by
  have hP := isProbabilityMeasure_etaLaw hM R h
  have i (b : M.Fld) : Integrable (M.obs b) (M.etaLaw R h) := (memLp_obs hM hb b).integrable one_le_two
  have e (η : M.Fld) : M.obs (c • b + c' • b') η = c * M.obs b η + c' * M.obs b' η := by
    simp only [ObsModel.obs, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  simp only [ObsModel.centred, e]
  rw [integral_add ((i b).const_mul c) ((i b').const_mul c'), integral_const_mul, integral_const_mul]
  ring

private theorem obsClass_linear (hM : M.IsAdmissible) (hb : M.IsBase R h) (b b' : M.Fld) (c c' : ℝ) : obsClass M R h (c • b + c' • b') = c • obsClass M R h b + c' • obsClass M R h b' := by
  refine Lp.ext ?_
  filter_upwards [obsClass_coe hM hb (c • b + c' • b'), obsClass_coe hM hb b, obsClass_coe hM hb b', Lp.coeFn_add (c • obsClass M R h b) (c' • obsClass M R h b'),
    Lp.coeFn_smul c (obsClass M R h b), Lp.coeFn_smul c' (obsClass M R h b')] with η h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₄, Pi.add_apply, h₅, h₆, Pi.smul_apply, Pi.smul_apply, h₂, h₃, centred_linear hM hb]
  rfl

/-- `b ↦ f_b` as a linear map. -/
private noncomputable def obsLin (hM : M.IsAdmissible) (hb : M.IsBase R h) : M.Fld →ₗ[ℝ] Lp ℝ 2 (M.etaLaw R h) where
  toFun := obsClass M R h
  map_add' b b' := by simpa only [one_smul] using obsClass_linear hM hb b b' 1 1
  map_smul' c b := by simpa only [zero_smul, add_zero, RingHom.id_apply] using obsClass_linear hM hb b 0 c 0

/-- The response as a bilinear form. -/
private noncomputable def responseLin (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) : M.Fld →ₗ[ℝ] M.Fld →ₗ[ℝ] ℝ :=
  (innerₗ (Lp ℝ 2 (M.etaLaw R h))).compl₁₂ (obsLin hM hb) ((LinearMap.id - (resolventCLM (M.energyRoot R) (M.etaLaw R h) κ).toLinearMap).comp (obsLin hM hb))

private theorem responseLin_apply (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (v b : M.Fld) : responseLin hM hb κ v b = M.response R h κ v b := (response_eq hM hb κ v b).symm

theorem response_symm (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (v b : M.Fld) : M.response R h κ v b = M.response R h κ b v := by
  rw [response_eq hM hb, response_eq hM hb, inner_sub_right, inner_sub_right, Semigroup.inner_resolventCLM _ hκ, real_inner_comm (obsClass M R h b) (obsClass M R h v),
    real_inner_comm (obsClass M R h b) (resolventCLM _ _ κ (obsClass M R h v))]

/-- The response in terms of its kernel. -/
theorem response_eq_responseMat (hM : M.IsAdmissible) (hb : M.IsBase R h) (κ : ℝ) (v b : M.Fld) : M.response R h κ v b = v ⬝ᵥ (M.responseMat R h κ *ᵥ b) := by
  have e (b : M.Fld) : b = ∑ x, b x • (Pi.single x (1 : ℝ) : M.Fld) := by
    funext y
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← responseLin_apply hM hb]
  conv_lhs => rw [e v, e b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, responseLin_apply, dotProduct, Matrix.mulVec, ObsModel.responseMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem response_nonneg (hM : M.IsAdmissible) (hb : M.IsBase R h) {κ : ℝ} (hκ : 0 < κ) (b : M.Fld) : 0 ≤ M.response R h κ b b := by
  rw [(slowPartForm M hM R h hb κ hκ b).2.2.2.2.1]
  exact add_nonneg (integral_nonneg fun η => sq_nonneg _)
    (mul_nonneg (inv_pos.2 hκ).le (integral_nonneg fun η => (mobility_posDef hM hb).posSemidef.dotProduct_mulVec_nonneg (M.slowGrad R h κ b η)))

end ObsForm

open ObsForm ResolventForm
open Phi44Eps.Proofs.Semigroup (resolventCLM)

/-- **The response is a symmetric bilinear form** (`Phi44Eps.ResponseBilinear.Stmt`, line 6163). -/
theorem responseBilinear : Phi44Eps.ResponseBilinear.Stmt := by
  intro M hM R h hb κ hκ
  refine ⟨response_eq_responseMat hM hb κ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun b => ?_, fun b b' c c' => ?_⟩
  · refine Matrix.IsHermitian.ext fun x y => ?_
    exact response_symm hM hb hκ _ _
  · rw [star_trivial, ← response_eq_responseMat hM hb]
    exact response_nonneg hM hb hκ b
  · have hU := obsClass_linear hM hb b b' c c'
    have e₁ : resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h (c • b + c' • b')) =
        c • resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b) + c' • resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b') := by
      rw [hU, map_add, map_smul, map_smul]
    have h₁ : M.slow R h κ (c • b + c' • b') =ᵐ[M.etaLaw R h] fun η => c * M.slow R h κ b η + c' * M.slow R h κ b' η := by
      rw [← slow_coe, e₁]
      filter_upwards [Lp.coeFn_add (c • resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)) (c' • resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b')),
        Lp.coeFn_smul c (resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b)), Lp.coeFn_smul c' (resolventCLM (M.energyRoot R) (M.etaLaw R h) κ (obsClass M R h b'))]
        with η a₁ a₂ a₃
      rw [a₁, Pi.add_apply, a₂, a₃]
      rfl
    -- the gradient is determined by the function
    have h₂ := (gradientUnique M hM R h hb _ _ _ _ (slow_hasGradient hM hb hκ (c • b + c' • b'))
      ((gradientUnique M hM R h hb _ _ _ _ (slow_hasGradient hM hb hκ b) (slow_hasGradient hM hb hκ b')).2.2.2 c c')).1 h₁
    filter_upwards [h₁, h₂] with η a₁ a₂
    exact ⟨a₁, a₂⟩

end Phi44Eps.Proofs
