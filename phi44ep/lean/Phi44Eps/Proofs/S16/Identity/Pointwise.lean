module

public import Phi44Eps.Statements.S16.DiffusionFacts
import Phi44Eps.Proofs.S16.Form.Bilinear
import Phi44Eps.Proofs.S16.Form.Gradient
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Form.SlowPart
import Phi44Eps.Proofs.S16.Identity.ByParts
import Phi44Eps.Proofs.S16.MeanDerivative.Laws
import Phi44Eps.Proofs.S16.Response.Signs
import Phi44Eps.Proofs.S9.Chain.Coarse

/-!
# The two-scale identity for a fixed observation

Paper `paper/phi44eps.tex`, lines 6347–6354: the steps in the proof of Proposition 16.4 for `h_ρ = k` and one vector `v`. With `v = ∇U'_v + ∇Y'_v` and `Σ_R = Σ_ρ + θ⁻¹ D_{ρ,R}` the integration by parts for
`F = Y'_v` gives `E[⟨v,J_b⟩] = 𝒟(U'_v,U_b) + mob - noise + κ E[Y'_v Y_b]`, and `E[Y'_v Y_b] = Γ_{κ'}(v,b) - κ'⁻¹ 𝒟(U'_v,U_b)`, all for the law `E_{ρ,k}`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.TwoScale

open ObsForm ObsResponse

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

/-- `Σ_R = Σ_ρ + θ⁻¹ D_{ρ,R}` (line 6350). -/
theorem mobility_add {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ≥0∞) : M.mobility R = M.mobility (.ofReal ρ) + M.θ⁻¹ • M.window ρ R := by
  have h1 : M.window M.s₀ R = M.window M.s₀ (.ofReal ρ) + M.window ρ R := Chain.window_add M.ε M.s₀ hρ R
  rw [ObsModel.mobility, h1, smul_add]
  rfl

/-- `E[Y'_v Y_b] = Γ_{κ'}(v,b) - κ'⁻¹ 𝒟(U'_v,U_b)` for the law `E_{ρ,k}` (line 6352). -/
private theorem integral_fast_fast (hM : M.IsAdmissible) {ρ : ℝ} (hρ : M.s₀ < ρ) {κ κ' : ℝ} (hκ' : 0 < κ') (b v k : M.Fld)
    (hU : M.HasGradient (.ofReal ρ) k (M.slow R h κ b) (M.slowGrad R h κ b)) :
    ∫ η, M.fast R h κ b η * M.fast (.ofReal ρ) k κ' v η ∂M.etaLaw (.ofReal ρ) k =
      M.response (.ofReal ρ) k κ' v b - κ'⁻¹ * M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' v) (M.slowGrad R h κ b) := by
  have hb := MeanDeriv.isBase_ofReal hM hρ k
  have hP := isProbabilityMeasure_etaLaw hM (.ofReal ρ) k
  have m1 := memLp_fast hM hb κ' v
  have m2 := memLp_centred hM (memLp_obs hM hb) b
  have m3 := (gradientUnique M hM _ k hb _ _ _ _ hU hU).2.1
  let c : ℝ := ∫ η, M.obs b η ∂M.etaLaw (.ofReal ρ) k - ∫ η, M.obs b η ∂M.etaLaw R h
  have i1 : Integrable (fun η => M.centred (.ofReal ρ) k b η * M.fast (.ofReal ρ) k κ' v η) (M.etaLaw (.ofReal ρ) k) := m2.integrable_mul m1
  have i2 : Integrable (fun η => c * M.fast (.ofReal ρ) k κ' v η) (M.etaLaw (.ofReal ρ) k) := (m1.integrable one_le_two).const_mul c
  have i3 : Integrable (fun η => M.fast (.ofReal ρ) k κ' v η * M.slow R h κ b η) (M.etaLaw (.ofReal ρ) k) := m1.integrable_mul m3
  have i4 : Integrable (fun η => M.centred (.ofReal ρ) k b η * M.fast (.ofReal ρ) k κ' v η + c * M.fast (.ofReal ρ) k κ' v η) (M.etaLaw (.ofReal ρ) k) := i1.add i2
  have e : ∫ η, M.fast R h κ b η * M.fast (.ofReal ρ) k κ' v η ∂M.etaLaw (.ofReal ρ) k =
      ∫ η, (M.centred (.ofReal ρ) k b η * M.fast (.ofReal ρ) k κ' v η + c * M.fast (.ofReal ρ) k κ' v η - M.fast (.ofReal ρ) k κ' v η * M.slow R h κ b η) ∂M.etaLaw (.ofReal ρ) k := by
    refine integral_congr_ae (.of_forall fun η => ?_)
    have h1 : M.fast R h κ b η = M.centred (.ofReal ρ) k b η + c - M.slow R h κ b η := by
      simp only [ObsModel.fast, ObsModel.centred, c]
      ring
    simp only [h1]
    ring
  rw [e, integral_sub i4 i3, integral_add i1 i2, integral_const_mul, integral_fast hM hb hκ' v, mul_zero, add_zero, energy_slowGrad hM hb κ' v hU, inv_mul_cancel_left₀ hκ'.ne', response_symm hM hb hκ' v b]
  rfl

/-- **The identity for `h_ρ = k`** (lines 6347–6354). -/
theorem identity_at (hM : M.IsAdmissible) (hb : M.IsBase R h) {ρ : ℝ} (hρ : M.s₀ < ρ) (hρR : .ofReal ρ < R) {κ κ' : ℝ} (hκ' : 0 < κ') (b v k : M.Fld)
    (hU : M.HasGradient (.ofReal ρ) k (M.slow R h κ b) (M.slowGrad R h κ b)) (i1 : Integrable (fun η => v ⬝ᵥ M.flux R h κ b η) (M.etaLaw (.ofReal ρ) k))
    (i2 : Integrable (fun η => M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η)) (M.etaLaw (.ofReal ρ) k))
    (i3 : Integrable (fun η => M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η))) (M.etaLaw (.ofReal ρ) k))
    (i4 : Integrable (fun η => M.fast (.ofReal ρ) k κ' v η * (M.hatNoise ρ R h k η ⬝ᵥ M.slowGrad R h κ b η)) (M.etaLaw (.ofReal ρ) k)) :
    ∫ η, v ⬝ᵥ M.flux R h κ b η ∂M.etaLaw (.ofReal ρ) k =
      κ * M.response (.ofReal ρ) k κ' v b + (1 - κ / κ') * M.energy (.ofReal ρ) k (M.slowGrad (.ofReal ρ) k κ' v) (M.slowGrad R h κ b) +
        ∫ η, M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η)) ∂M.etaLaw (.ofReal ρ) k -
        ∫ η, M.fast (.ofReal ρ) k κ' v η * (M.hatNoise ρ R h k η ⬝ᵥ M.slowGrad R h κ b η) ∂M.etaLaw (.ofReal ρ) k := by
  have hbk := MeanDeriv.isBase_ofReal hM hρ k
  have hY : M.HasGradient (.ofReal ρ) k (M.fast (.ofReal ρ) k κ' v) (M.fastGrad (.ofReal ρ) k κ' v) := by
    have h1 := (gradientUnique M hM _ k hbk _ _ _ _ (centred_hasGradient hM hbk v) (slow_hasGradient hM hbk hκ' v)).2.2.2 1 (-1)
    simp only [one_mul, neg_mul, one_smul, neg_smul, ← sub_eq_add_neg] at h1
    exact h1
  have key := integral_byParts hM hb hρ hρR κ b k hY
  rw [integral_fast_fast hM hρ hκ' b v k hU] at key
  have e : ∫ η, (M.slowGrad R h κ b η ⬝ᵥ (M.mobility R *ᵥ M.fastGrad (.ofReal ρ) k κ' v η) + M.fast (.ofReal ρ) k κ' v η * (M.hatNoise ρ R h k η ⬝ᵥ M.slowGrad R h κ b η)) ∂M.etaLaw (.ofReal ρ) k =
      ∫ η, (v ⬝ᵥ M.flux R h κ b η - M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η) -
        M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η)) + M.fast (.ofReal ρ) k κ' v η * (M.hatNoise ρ R h k η ⬝ᵥ M.slowGrad R h κ b η)) ∂M.etaLaw (.ofReal ρ) k := by
    refine integral_congr_ae (.of_forall fun η => ?_)
    have h1 : M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility R *ᵥ M.slowGrad R h κ b η) = M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η) +
        M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η)) := by
      rw [mobility_add (hM.s₀_pos.trans hρ) R, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [mobility_symm hM hb (M.slowGrad R h κ b η), ObsModel.fastGrad, sub_dotProduct, h1, ObsModel.flux]
    ring
  have i12 : Integrable (fun η => v ⬝ᵥ M.flux R h κ b η - M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η)) (M.etaLaw (.ofReal ρ) k) := i1.sub i2
  have i123 : Integrable (fun η => v ⬝ᵥ M.flux R h κ b η - M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.mobility (.ofReal ρ) *ᵥ M.slowGrad R h κ b η) -
      M.θ⁻¹ * (M.slowGrad (.ofReal ρ) k κ' v η ⬝ᵥ (M.window ρ R *ᵥ M.slowGrad R h κ b η))) (M.etaLaw (.ofReal ρ) k) := i12.sub i3
  rw [e, integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2] at key
  rw [ObsModel.energy] at key ⊢
  have h2 : κ / κ' = κ * κ'⁻¹ := div_eq_mul_inv _ _
  rw [h2]
  linear_combination key

end Phi44Eps.Proofs.TwoScale
