module

public import SigmaModel.Proofs.Step.WindowRetained.FullGaussianMoment
public import SigmaModel.Proofs.Step.WindowRetained.GaussianEnvelope

/-! Full-law Gaussian moments of the regional polynomial envelopes,
LowWindowRetainedBound, L2028–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory

theorem full_polynomial_envelope (q a b : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} (X : StepOn ℝ n Lattice Lattice) (B : Finset Lattice)
      (K D N : ℝ), 0 ≤ K → 1 ≤ D → 0 ≤ N → 1 ≤ X.big → 1 ≤ X.b →
      let I := X.free B ∅ × Fin n
      let cov : Matrix I I ℝ := Matrix.kronecker (X.matC B ∅) 1
      cov.PosSemidef → (∀ i, cov i i ≤ K) →
      1+(Fintype.card I:ℝ) ≤ D*X.big^4 →
      let f := fun z : I → ℝ => N*X.big^a*X.b^b*(1+‖z‖)^q
      Integrable f (X.noise n B ∅) ∧
      (∫ z, f z ∂X.noise n B ∅) ≤
        (N*C*D^q*(1+Real.sqrt K)^q)*X.big^(a+4*q)*X.b^b := by
  obtain ⟨C,hC,h⟩ := coordinate_polynomial_moment q
  refine ⟨C,hC,?_⟩
  intro n X B K D N hK hD hN hbig hb I cov hPSD hdiag hsize f
  have hi : Integrable (fun z : I → ℝ => (1+‖z‖)^q) (X.noise n B ∅) :=
    Bg.Homotopy.gaussian_power_integrable (0 : I → ℝ) cov q
  refine ⟨hi.const_mul _,?_⟩
  dsimp only [f]
  rw [integral_const_mul]
  have hM := h cov K hPSD hK hdiag
  calc
    _ ≤ (N*X.big^a*X.b^b)*(C*(D*X.big^4)^q*(1+Real.sqrt K)^q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hM.trans (by gcongr)
    _ = _ := by rw [mul_pow,← pow_mul,pow_add]; ring

end SigmaModel.WindowRetained
