module

public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# EuclidIBP
P2:L2546, L3131–3133. Coordinate integration by parts using polynomial integrability.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.EuclidGibbs

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

theorem polynomial_integrable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) :
    Integrable f (euclidLaw b W) := by
  let := law_probability (density_integrable hb hW)
  exact (polynomial_memLp hb hW hf 1).integrable (by simp)

theorem polynomial_weighted_integrable {W : EuclidCoords ι d → ℝ} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidPotential W γ)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) :
    Integrable (fun z => Real.exp (-b * W z) * f z) := by
  obtain ⟨A, k, hA, hbound⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hbound
  exact weighted_integrable hb hW hf.1.continuous hA hbound

omit [DecidableEq ι] in
theorem integral_law {W : EuclidCoords ι d → ℝ} {b : ℝ}
    (hW : Continuous W) (hp : 0 < euclidPartition b W) (f : EuclidCoords ι d → ℝ) :
    (∫ z, f z ∂euclidLaw b W) =
      (euclidPartition b W)⁻¹ * ∫ z, Real.exp (-b * W z) * f z := by
  have hm : Measurable (fun z => ENNReal.ofReal (Real.exp (-b * W z))) :=
    (Real.continuous_exp.comp (continuous_const.mul hW)).measurable.ennreal_ofReal
  have ht : ∀ᵐ z ∂volume, ENNReal.ofReal (Real.exp (-b * W z)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [euclidLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le),
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]

private theorem density_derivative {W : EuclidCoords ι d → ℝ} {b : ℝ}
    (hW : Differentiable ℝ W) (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
    Bg.coordDeriv c (fun z => Real.exp (-b * W z)) z =
      -b * euclidGrad W z c * Real.exp (-b * W z) := by
  unfold Bg.coordDeriv euclidGrad
  rw [((hW z).hasFDerivAt.const_mul (-b)).exp.fderiv]
  simp only [smul_apply, smul_eq_mul, Bg.coordDeriv]
  ring

end SigmaModel.EuclidGibbs

namespace SigmaModel

open EuclidGibbs

theorem EuclidIBP.proof : EuclidIBP.Stmt := by
  intro ι _ _ d γ b W f hb hW hf
  dsimp only
  intro c
  have hd := Bg.Homotopy.jets_coordDeriv hf c
  have hg := Bg.Homotopy.jets_coordDeriv hW.2.1 c
  have hm : Bg.HasPolynomialJets (fun z => f z * euclidGrad W z c) :=
    Bg.Homotopy.jets_mul hf hg
  refine ⟨polynomial_integrable hb hW hd, polynomial_integrable hb hW hm, ?_⟩
  let p (z : EuclidCoords ι d) := Real.exp (-b * W z)
  let v : EuclidCoords ι d := Pi.single c 1
  have hi₀ : Integrable (fun z => f z * p z) := by
    simpa only [p, mul_comm] using polynomial_weighted_integrable hb hW hf
  have hi₁ : Integrable (fun z => fderiv ℝ f z v * p z) := by
    simpa only [p, v, Bg.coordDeriv, mul_comm] using
      polynomial_weighted_integrable hb hW hd
  have heq (z : EuclidCoords ι d) :
      f z * fderiv ℝ p z v = -b * (p z * (f z * euclidGrad W z c)) := by
    change f z * Bg.coordDeriv c p z = _
    rw [density_derivative (hW.2.1.1.differentiable (by simp))]
    dsimp [p]
    ring
  have hi₂ : Integrable (fun z => f z * fderiv ℝ p z v) := by
    simp_rw [heq]
    exact (polynomial_weighted_integrable hb hW hm).const_mul (-b)
  have hp : Differentiable ℝ p := by
    exact ((hW.2.1.1.differentiable (by simp)).const_mul (-b)).exp
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun z _ => hf.1.differentiable (by simp) z) (fun z _ => hp z)
  have hZ := partition_pos (density_integrable hb hW)
  rw [integral_law hW.2.1.1.continuous hZ, integral_law hW.2.1.1.continuous hZ]
  simp_rw [heq, integral_const_mul] at h
  have hh : (∫ z, p z * Bg.coordDeriv c f z) =
      b * ∫ z, p z * (f z * euclidGrad W z c) := by
    simpa only [v, Bg.coordDeriv, mul_comm, neg_mul, neg_inj] using h.symm
  change (euclidPartition b W)⁻¹ * (∫ z, p z * Bg.coordDeriv c f z) =
    b * ((euclidPartition b W)⁻¹ * ∫ z, p z * (f z * euclidGrad W z c))
  rw [hh]
  ring

end SigmaModel
