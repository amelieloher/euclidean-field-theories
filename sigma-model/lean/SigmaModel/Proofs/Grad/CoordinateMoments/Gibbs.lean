module

public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# GradCoordinateMoments: moments of a perturbed Gaussian
P2:L3131–3134. Integration by parts with `1` and with a coordinate, for a potential whose
gradient is a linear form `M z` plus a remainder `J`, gives the mean and the second moments
in terms of the inverse of `M`. No hypotheses of the gradient part are used.
-/

public section

namespace SigmaModel.GradCoordinateMoments

open MeasureTheory Finset Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The first and second moment identities. -/
theorem moment_identities {W : EuclidCoords ι d → ℝ} {γ b : ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (M N : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ)
    (hNM : N * M = 1) (J : EuclidCoord ι d → EuclidCoords ι d → ℝ)
    (hgrad : ∀ z c, euclidGrad W z c = J c z + ∑ c', M c c' * z c')
    (hJ : ∀ c, MemLp (J c) 2 (euclidLaw b W))
    (hz : ∀ c : EuclidCoord ι d, MemLp (fun z => z c) 2 (euclidLaw b W)) :
    (∀ e, ∫ z, z e ∂euclidLaw b W = -∑ c, N e c * ∫ z, J c z ∂euclidLaw b W) ∧
    ∀ c e, ∫ z, z c * z e ∂euclidLaw b W =
      b⁻¹ * N c e - ∑ w, N c w * ∫ z, J w z * z e ∂euclidLaw b W := by
  set μ := euclidLaw b W with hμ
  have hprob : IsProbabilityMeasure μ := (EuclidNormalize.proof d γ b W hb hW).2.2.1
  have hz1 (c : EuclidCoord ι d) : Integrable (fun z => z c) μ := (hz c).integrable one_le_two
  have hJ1 (c : EuclidCoord ι d) : Integrable (J c) μ := (hJ c).integrable one_le_two
  have hzz (c e : EuclidCoord ι d) : Integrable (fun z => z c * z e) μ :=
    (hz c).integrable_mul (hz e)
  have hJz (c e : EuclidCoord ι d) : Integrable (fun z => J c z * z e) μ :=
    (hJ c).integrable_mul (hz e)
  have halg := Bg.HasPolynomialJetsAlgebra.proof (ι := EuclidCoord ι d) (fun _ => 0) (fun _ => 0)
  have h00 : Bg.HasPolynomialJets (fun _ : EuclidCoords ι d => (0 : ℝ)) :=
    ⟨contDiff_const, fun r => ⟨0, 0, le_rfl, fun z => by simp⟩⟩
  have hpoly := halg h00 h00
  have hconst : Bg.HasPolynomialJets (fun _ : EuclidCoords ι d => (1 : ℝ)) := hpoly.2.2.1 1
  have hcoord (e : EuclidCoord ι d) : Bg.HasPolynomialJets (fun z : EuclidCoords ι d => z e) :=
    hpoly.2.2.2.1 e
  have hibp (f : EuclidCoords ι d → ℝ) (hf : Bg.HasPolynomialJets f) (c : EuclidCoord ι d) :=
    EuclidIBP.proof d γ b W f hb hW hf c
  -- integration by parts with the constant
  have h1 (c : EuclidCoord ι d) :
      (∫ z, J c z ∂μ) + ∑ c', M c c' * ∫ z, z c' ∂μ = 0 := by
    obtain ⟨-, -, he⟩ := hibp _ hconst c
    have h0 : (∫ z, Bg.coordDeriv c (fun _ : EuclidCoords ι d => (1 : ℝ)) z ∂μ) = 0 := by
      simp [Bg.coordDeriv]
    rw [← hμ, h0] at he
    have h2 : (∫ z, (1 : ℝ) * euclidGrad W z c ∂μ) = 0 :=
      (mul_eq_zero.mp he.symm).resolve_left hb.ne'
    simp only [one_mul, hgrad] at h2
    rw [integral_add (hJ1 c) (integrable_finsetSum _ fun c' _ => (hz1 c').const_mul _),
      integral_finsetSum _ fun c' _ => (hz1 c').const_mul _] at h2
    simpa only [integral_const_mul] using h2
  -- integration by parts with a coordinate
  have h2 (c e : EuclidCoord ι d) :
      (∫ z, J c z * z e ∂μ) + ∑ c', M c c' * ∫ z, z c' * z e ∂μ =
        b⁻¹ * (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) c e := by
    obtain ⟨-, -, he⟩ := hibp _ (hcoord e) c
    have h0 : (∫ z, Bg.coordDeriv c (fun z : EuclidCoords ι d => z e) z ∂μ) =
        (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) c e := by
      have h (z : EuclidCoords ι d) : Bg.coordDeriv c (fun z : EuclidCoords ι d => z e) z =
          (1 : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ) c e := by
        unfold Bg.coordDeriv
        rw [(hasFDerivAt_apply e z).fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply,
          one_apply]
        exact if_congr eq_comm rfl rfl
      simp only [h, integral_const, probReal_univ, one_smul]
    rw [← hμ, h0] at he
    have h3 : (fun z => z e * euclidGrad W z c) =
        fun z => J c z * z e + ∑ c', M c c' * (z c' * z e) := by
      funext z
      rw [hgrad, mul_add, mul_sum, mul_comm (z e)]
      exact congrArg _ (sum_congr rfl fun c' _ => by ring)
    rw [h3, integral_add (hJz c e) (integrable_finsetSum _ fun c' _ => (hzz c' e).const_mul _),
      integral_finsetSum _ fun c' _ => (hzz c' e).const_mul _] at he
    simp only [integral_const_mul] at he
    rw [he, inv_mul_cancel_left₀ hb.ne']
  refine ⟨fun e => ?_, fun c e => ?_⟩
  · have hm : M *ᵥ (fun c => ∫ z, z c ∂μ) = -fun c => ∫ z, J c z ∂μ := by
      funext c
      exact eq_neg_of_add_eq_zero_right (h1 c)
    have h := congrArg (N *ᵥ ·) hm
    simp only [mulVec_mulVec, hNM, one_mulVec, mulVec_neg] at h
    exact congrFun h e
  · set S : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ :=
      of fun c e => ∫ z, z c * z e ∂μ with hS
    set T : Matrix (EuclidCoord ι d) (EuclidCoord ι d) ℝ :=
      of fun c e => ∫ z, J c z * z e ∂μ with hT
    have hMS : M * S = b⁻¹ • 1 - T := by
      ext c e
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← h2 c e, mul_apply]
      exact (add_sub_cancel_left _ _).symm
    have h : S = N * (b⁻¹ • 1 - T) := by
      rw [← hMS, ← Matrix.mul_assoc, hNM, Matrix.one_mul]
    have h' := congrFun₂ h c e
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, mul_apply] at h'
    exact h'

end SigmaModel.GradCoordinateMoments
