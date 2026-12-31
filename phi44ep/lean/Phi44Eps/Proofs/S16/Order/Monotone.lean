module

public import Phi44Eps.Statements.S16.DiffusionFacts
public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.Association.Main
import Phi44Eps.Proofs.Foundations.DiffusionOrder.Main
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S16.Form.Law

/-!
# The semigroup preserves order, and association

Paper `paper/phi44eps.tex`, lines 6146–6148. The targets are `obsSemigroupMono` and `obsAssociation`. The law of `h_s` is `e^{-U}` with the energy `U` of `ObservationEnergy.Stmt`, and the entries of `D_{s,R} ∂²U` off the diagonal
are at most zero. For the diffusion of `η` the mobility is `Bᵀ B = θ² Σ_R = θ D_{s₀,R}`, a positive multiple of `D_{s₀,R}`. For the association of `h_s` we take `B = D_{s,R}^{1/2}`; the entries of `D_{s,R}` are nonnegative.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Phi44Eps.Proofs

open ObsForm

/-- `Bᵀ B = θ D_{s₀,R}` for `B = θ Σ_R^{1/2}`. -/
private theorem energyRoot_sq {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld} (hM : M.IsAdmissible) (hb : M.IsBase R h) : (M.energyRoot R)ᵀ * M.energyRoot R = M.θ • M.window M.s₀ R := by
  rw [ObsModel.energyRoot, Matrix.transpose_smul, mobilityRoot_transpose, Matrix.smul_mul, Matrix.mul_smul, mobilityRoot_mul_self hM hb, M.θ_smul_mobility (θ_pos hM).ne']

/-- **The semigroup preserves order** (`Phi44Eps.ObsSemigroupMono.Stmt`, line 6146). -/
theorem obsSemigroupMono : Phi44Eps.ObsSemigroupMono.Stmt := by
  intro M hM R h hb f t ht hf
  obtain ⟨-, -, hU, -, hlaw, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  have e : M.etaLaw R h = gibbsMeasure (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) := hlaw
  have hB := isUnit_det_energyRoot hM hb
  have hoff (φ : M.Fld) (x y : TorusSite M.N) (hxy : x ≠ y) :
      ((M.energyRoot R)ᵀ * M.energyRoot R * spinHessian (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h) φ) x y ≤ 0 := by
    rw [energyRoot_sq hM hb, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (θ_pos hM).le ((hk φ).2.2 x y hxy)
  revert f
  rw [e]
  rintro f ⟨F, hF, hfF⟩
  have hFm : MemLp F 2 (gibbsMeasure (Phi44Eps.observationEnergy M.N M.ε M.g M.lam M.s₀ R h)) := (Lp.memLp f).ae_eq hfF
  have hfe : hFm.toLp F = f := Lp.ext (hFm.coeFn_toLp.trans hfF.symm)
  obtain ⟨G, hG, hG'⟩ := (diffusionPreservesOrder _ (M.energyRoot R) _ hB hU hoff F hFm hF).1 t ht
  exact ⟨G, hG, hfe ▸ hG'⟩

/-- **Association** (`Phi44Eps.ObsAssociation.Stmt`, line 6148). -/
theorem obsAssociation : Phi44Eps.ObsAssociation.Stmt := by
  intro M hM R h hb s hs hsR F F' hF hF' hFm hFm'
  obtain ⟨hD, hD₀, hU, -, hlaw, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h s hM.ε_nonneg hM.ε_le hM.param hb.chain (hM.s₀_pos.trans_le hs) hsR
  have e : M.obsLaw s R h = gibbsMeasure (Phi44Eps.observationEnergy M.N M.ε M.g M.lam s R h) := hlaw
  have hsq := GaussianParts.sqrt_mul_sqrt hD.posSemidef
  have hsq' : (CFC.sqrt (torusWindowMatrix M.N M.ε s R))ᵀ * CFC.sqrt (torusWindowMatrix M.N M.ε s R) = torusWindowMatrix M.N M.ε s R := by rw [GaussianParts.sqrt_transpose, hsq]
  have hdet : IsUnit (CFC.sqrt (torusWindowMatrix M.N M.ε s R)).det := by
    have h₁ := (Matrix.isUnit_iff_isUnit_det _).1 hD.isUnit
    rw [← hsq, Matrix.det_mul] at h₁
    exact isUnit_of_mul_isUnit_left h₁
  obtain ⟨G, hG, hFG⟩ := hFm
  obtain ⟨G', hG', hFG'⟩ := hFm'
  have hc : cov[F, F'; M.obsLaw s R h] = cov[G, G'; M.obsLaw s R h] := by
    rw [covariance, covariance, integral_congr_ae hFG, integral_congr_ae hFG']
    exact integral_congr_ae (by filter_upwards [hFG, hFG'] with k h₁ h₂ using by rw [h₁, h₂])
  rw [hc]
  have hGm := hF.ae_eq hFG
  have hGm' := hF'.ae_eq hFG'
  rw [e] at hGm hGm' ⊢
  exact diffusionAssociation _ (CFC.sqrt (torusWindowMatrix M.N M.ε s R)) _ hdet hU (by rwa [hsq']) (fun φ x y hxy => by rw [hsq']; exact (hk φ).2.2 x y hxy) G G' hG hG' hGm hGm'

end Phi44Eps.Proofs
