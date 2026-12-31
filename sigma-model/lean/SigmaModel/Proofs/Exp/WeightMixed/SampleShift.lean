module

public import SigmaModel.Statements.Exp.WeightContinuity
import SigmaModel.Proofs.Obs.Gaussian.Coordinates

/-! # Noise translation for WeightMixedDomain (L7080–L7085)



-/

public section

namespace SigmaModel.WeightMixedDomain

/-- Translating ambient noise compensates for a change of tangent mean. -/
theorem tangentNoiseShift {n : ℕ} (T : Amb n) (z : Fin n → ℝ) (μ μ' : Amb n)
    {ε : ℝ} (hε : ε ≠ 0) (h : tang T μ = μ) (h' : tang T μ' = μ') :
    μ' + ε • tang T (WithLp.toLp 2 z) =
      μ + ε • tang T (WithLp.toLp 2 fun i => z i + ε⁻¹ * (μ' - μ) i) := by
  have e : (WithLp.toLp 2 fun i => z i + ε⁻¹ * (μ' - μ) i : Amb n) =
      WithLp.toLp 2 z + ε⁻¹ • (μ' - μ) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  rw [e]
  simp only [← GaussianCoordinates.tang_apply] at h h' ⊢
  rw [map_add, map_smul, map_sub, h, h', smul_add, smul_smul,
    mul_inv_cancel₀ hε, one_smul]
  abel

private theorem tang_mu {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')
    {x : G} (hx : x ∈ X.free s.B s.m) :
    tang (X.parent s.V x : Amb n) (X.mu s x) = X.mu s x := by
  classical
  simp only [StepOn.mu, hx, dite_true, tangentMean]
  simp only [← GaussianCoordinates.tang_apply]
  rw [map_neg]
  congr 1
  rw [GaussianCoordinates.tang_apply, GaussianCoordinates.tang_apply]
  exact GaussianCoordinates.tang_eq_self _ ⟨_, GaussianCoordinates.tang_mem _ _⟩

/-- At fixed geometry and noise scale, a translation carries the second sample into the
first. Only the step operators, roots and polynomial coefficients can change. -/
theorem sample_eq_shift {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepData) (O' : StepOps Lattice Lattice)
    (S' : StepGeometry) (a' : PolyCoef) (T : Periods G) (T' : Periods G')
    (F : TermFamily 𝕜 n G) (Kf : WeightFamily 𝕜 n G)
    (hε : X.eps ≠ 0) (B : Finset G') (m : Finset (Mark G G')) (V : Config G' n) :
    let Y : StepOn 𝕜 n G G' := ⟨X, T, T', F, Kf⟩
    let Y' : StepOn 𝕜 n G G' := ⟨{ X with O := O', S := S', poly := a' }, T, T', F, Kf⟩
    ∀ (η : Config (Y.fixed B m) n) (Z : Y.free B m × Fin n → ℝ),
      Y'.sample B m V η Z = Y.sample B m V η fun p => Z p + X.eps⁻¹ *
        (Y'.mu ⟨B, m, V, Y.withFixed B m V η⟩ p.1 -
          Y.mu ⟨B, m, V, Y.withFixed B m V η⟩ p.1) p.2 := by
  classical
  intro Y Y' η Z
  funext x
  by_cases hx : x ∈ Y.free B m
  · have hx' : x ∈ Y'.free B m := hx
    simp only [StepOn.sample, hx, hx', dite_true, tangentSample]
    exact congrArg (chartSpin (Y.parent V x)) (tangentNoiseShift _
      (fun i => Z (⟨x, hx⟩, i)) _ _ hε
      (tang_mu Y ⟨B, m, V, Y.withFixed B m V η⟩ hx)
      (tang_mu Y' ⟨B, m, V, Y.withFixed B m V η⟩ hx'))
  · have hx' : x ∉ Y'.free B m := hx
    simp only [StepOn.sample, hx, hx', dite_false]
    rfl

end SigmaModel.WeightMixedDomain
