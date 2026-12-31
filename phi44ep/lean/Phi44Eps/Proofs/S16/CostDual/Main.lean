module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.S16.CostDual.Pairing
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.MeanDerivative.Laws

/-!
# The cost: lower bound and dual form

Paper `paper/phi44eps.tex`, e.obs.lower (line 6251) and e.obs.dual (line 6456). The targets are `costLowerBound` and `costDual`.

**Lower bound.** Only the function `F = U_v` is used in the supremum, and no spectral measure. Let `V = Var(X_v)`, `D = 𝒟(U_v)`, `A = cov(X_v, U_v) = E[U_v²] + D/κ`, so that `T ≥ A²/D`. Then
`κA²/D ≥ E[U_v²]`. With `V = A + E[(X_v - E X_v) Y_v]`, `Γ = E[Y_v²] + D/κ` and `E[(X_v - E X_v - s Y_v)²] ≥ 0` at `s = κA/D`, and `Γ² ≤ V E[Y_v²]`,
one gets `V² ≤ Γ (V + κA²/D)`.

**Dual form.** With `g = K_r^{1/2} ∂E[F]` and `u = g/ς` the left side is `S = ⟨K_r^{1/2} u, ∂E[F]⟩ = ∑ ς u²`, so `S²/𝒟(F) ≤ N_r r^{2α} S`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs

open ObsForm

/-- **The cost bounds the slow part, and the response from below** (`Phi44Eps.CostLowerBound.Stmt`, line 6251). -/
theorem costLowerBound : Phi44Eps.CostLowerBound.Stmt := by
  intro M hM R h hR κ hκ v
  have hb := MeanDeriv.isBase_ofReal hM hR h
  have hG := slow_hasGradient hM hb hκ v
  have hU := CostDual.memLp_of_hasGradient hM hb hG
  have hX := memLp_centred hM (memLp_obs hM hb) v
  have hY : MemLp (M.fast (.ofReal R) h κ v) 2 (M.etaLaw (.ofReal R) h) := hX.sub hU
  obtain ⟨e₁, e₂⟩ := CostDual.slow_identities hM hb hκ v
  have e₃ := (slowPartForm M hM _ h hb κ hκ v).2.2.2.2.1
  have e₄ := CostDual.pairing_eq hM hR h v hU
  have e₅ := CostDual.integral_centred_sq hM hb v
  have hD₀ := CostDual.energy_nonneg hM hb (M.slowGrad (.ofReal R) h κ v)
  have hu₀ : 0 ≤ ∫ η, M.slow (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h := integral_nonneg fun η => sq_nonneg _
  have hE₀ : 0 ≤ ∫ η, M.fast (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h := integral_nonneg fun η => sq_nonneg _
  have hV₀ : 0 ≤ Var[M.obs v; M.etaLaw (.ofReal R) h] := variance_nonneg _ _
  have hBE : M.response (.ofReal R) h κ v v ^ 2 ≤ Var[M.obs v; M.etaLaw (.ofReal R) h] * ∫ η, M.fast (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h :=
    e₅ ▸ CostDual.sq_integral_mul_le hX hY
  -- the square of `X_v - E X_v - s Y_v`
  have hq (s : ℝ) : 0 ≤ Var[M.obs v; M.etaLaw (.ofReal R) h] - 2 * s * M.response (.ofReal R) h κ v v + s ^ 2 * ∫ η, M.fast (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h := by
    have i₁ : Integrable (fun η => 2 * s * (M.centred (.ofReal R) h v η * M.fast (.ofReal R) h κ v η)) (M.etaLaw (.ofReal R) h) := (hX.integrable_mul hY).const_mul _
    have i₂ : Integrable (fun η => s ^ 2 * M.fast (.ofReal R) h κ v η ^ 2) (M.etaLaw (.ofReal R) h) := hY.integrable_sq.const_mul _
    have i₃ : Integrable (fun η => M.centred (.ofReal R) h v η ^ 2 - 2 * s * (M.centred (.ofReal R) h v η * M.fast (.ofReal R) h κ v η)) (M.etaLaw (.ofReal R) h) := hX.integrable_sq.sub i₁
    rw [← e₅, ObsModel.response, ← integral_const_mul, ← integral_const_mul, ← integral_sub hX.integrable_sq i₁, ← integral_add i₃ i₂]
    refine integral_nonneg fun η => (sq_nonneg (M.centred (.ofReal R) h v η - s * M.fast (.ofReal R) h κ v η)).trans_eq ?_
    ring
  rcases hD₀.eq_or_lt with hD | hD
  · -- the energy is zero: all terms vanish
    have h₁ := CostDual.integral_centred_mul_eq_zero hM hb hG hD.symm v
    rw [h₁, ← hD, mul_zero, add_zero] at e₁
    have h₃ : M.response (.ofReal R) h κ v v = 0 := by
      have h₄ := energy_slowGrad hM hb κ v (centred_hasGradient hM hb v)
      have h₅ : M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ v) (fun _ => v) = 0 := by
        rw [ObsModel.energy, integral_congr_ae (g := fun _ => (0 : ℝ)) ((CostDual.gradient_eq_zero hM hb hG hD.symm).mono fun η hη => by simp [hη]), integral_zero]
      rw [h₅] at h₄
      rw [ObsModel.response, ← (mul_eq_zero.1 h₄.symm).resolve_left hκ.ne']
      exact integral_congr_ae (Eventually.of_forall fun η => mul_comm _ _)
    rw [h₁, h₃, add_zero] at e₂
    rw [← e₁, e₂]
    simp
  · have hT := M.le_costOf (u := M.mobility (.ofReal R) *ᵥ v) hG hD
    rw [e₄] at hT
    generalize M.costOf (.ofReal R) h (M.mobility (.ofReal R) *ᵥ v) = T at hT ⊢
    generalize M.energy (.ofReal R) h (M.slowGrad (.ofReal R) h κ v) (M.slowGrad (.ofReal R) h κ v) = D at *
    generalize ∫ η, M.centred (.ofReal R) h v η * M.slow (.ofReal R) h κ v η ∂M.etaLaw (.ofReal R) h = A at *
    generalize ∫ η, M.slow (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h = u at *
    generalize ∫ η, M.fast (.ofReal R) h κ v η ^ 2 ∂M.etaLaw (.ofReal R) h = E at *
    generalize M.response (.ofReal R) h κ v v = Γ at *
    generalize Var[M.obs v; M.etaLaw (.ofReal R) h] = V at *
    have hκD : 0 < κ⁻¹ * D := mul_pos (inv_pos.2 hκ) hD
    have hΓ : 0 ≤ Γ := by linarith only [e₃, hE₀, hκD]
    constructor
    · refine le_trans ?_ (mul_le_mul_right hT (ENNReal.ofReal κ))
      rw [← ENNReal.ofReal_mul hκ.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : κ * (A ^ 2 / D) - u = κ / D * u ^ 2 + u + κ⁻¹ * D := by
        rw [e₁]
        field_simp
        ring
      have h₂ : 0 ≤ κ / D * u ^ 2 := by positivity
      linarith only [h₁, h₂, hu₀, hκD]
    · refine le_trans ?_ (mul_le_mul_right (add_le_add_right (mul_le_mul_right hT (ENNReal.ofReal κ)) (ENNReal.ofReal V)) (ENNReal.ofReal Γ))
      rw [← ENNReal.ofReal_mul hκ.le, ← ENNReal.ofReal_add hV₀ (by positivity), ← ENNReal.ofReal_mul hΓ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h₁ : Γ * (V + κ * (A ^ 2 / D)) - V ^ 2 = (V * E - Γ ^ 2) + κ⁻¹ * D * (V - 2 * (κ * A / D) * Γ + (κ * A / D) ^ 2 * E) := by
        rw [e₂, e₃]
        field_simp
        ring
      have h₂ := mul_nonneg hκD.le (hq (κ * A / D))
      linarith only [h₁, h₂, hBE]

/-- `K_r^{1/2}` is symmetric. -/
private theorem smooth_symm (M : ObsModel) (r : ℝ) (v w : M.Fld) : (M.smooth r *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (M.smooth r *ᵥ w) := by
  have e : (M.smooth r)ᵀ = M.smooth r := by
    ext x y
    rw [Matrix.transpose_apply, ObsModel.smooth, halfSmoothMatrix, Matrix.circulant_apply, Matrix.circulant_apply, ← neg_sub]
    exact (torusFourier M.N).2.2.2.2.2.1 (fun u => Real.exp (-(r ^ 2 / 2) * u)) _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e]

/-- **The dual form of the cost** (`Phi44Eps.CostDual.Stmt`, line 6456). -/
theorem costDual : Phi44Eps.CostDual.Stmt := by
  intro M hM r h hr F V hF
  have h₀ := hM.s₀_pos
  have hs : M.s₀ < r := by linarith only [h₀, hr]
  have hr₀ : 0 < r := h₀.trans hs
  have hb := MeanDeriv.isBase_ofReal hM hs h
  rcases (CostDual.energy_nonneg hM hb V).eq_or_lt with hD | hD
  · simp [CostDual.meanGrad_eq_zero hM hs hF hD.symm]
  have hς (x : TorusSite M.N) : 0 < M.size r x h := zero_lt_one.trans_le (one_le_obsSize hr₀.le x h)
  let g : M.Fld := M.smooth r *ᵥ M.meanGrad (.ofReal r) F h
  let u : M.Fld := fun x => g x / M.size r x h
  change ENNReal.ofReal (∑ x, g x ^ 2 / M.size r x h) ≤ _
  set S := ∑ x, g x ^ 2 / M.size r x h with hS
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hς x).le
  rcases hS₀.eq_or_lt with hS₁ | hS₁
  · simp [← hS₁]
  have e₁ : (M.smooth r *ᵥ u) ⬝ᵥ M.meanGrad (.ofReal r) F h = S := by
    rw [smooth_symm]
    exact Finset.sum_congr rfl fun x _ => by simp only [u, g]; ring
  have e₂ : M.sizeNormSq r h u = S := Finset.sum_congr rfl fun x _ => by
    have := (hς x).ne'
    simp only [u]
    field_simp
  have hu : u ≠ 0 := by
    rintro hu
    rw [hu, ObsModel.sizeNormSq] at e₂
    simp at e₂
    exact hS₁.ne e₂
  have hrα : 0 < r ^ (2 * M.α) := Real.rpow_pos_of_pos hr₀ _
  have h₁ := M.le_costOf (u := M.smooth r *ᵥ u) hF hD
  rw [e₁] at h₁
  have h₂ : M.costOf (.ofReal r) h (M.smooth r *ᵥ u) / ENNReal.ofReal (r ^ (2 * M.α) * S) ≤ M.cost r := by
    rw [← e₂]
    exact le_iSup₂_of_le h u (le_iSup_of_le hu le_rfl)
  refine le_trans ?_ (mul_le_mul_left ((ENNReal.div_le_div_right h₁ _).trans h₂) _)
  rw [← ENNReal.ofReal_div_of_pos (mul_pos hrα hS₁), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  field_simp

end Phi44Eps.Proofs
