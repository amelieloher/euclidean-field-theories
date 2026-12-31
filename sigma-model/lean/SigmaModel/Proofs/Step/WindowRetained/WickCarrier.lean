module

public import SigmaModel.Proofs.Step.WindowRetained.WickWindow
public import SigmaModel.Proofs.Step.WindowRetained.NoiseCarrier

/-! Exact evaluation of retained window moments on a complete finite Gaussian carrier,
LowWindowRetainedBound, L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset

variable {A G G' : Type} [Fintype A] [DecidableEq A]
  [AddCommGroup G] [AddCommGroup G']

/-- All retained terms and their products are integrable, and the finite Wick identity
holds in a single Gaussian marginal. -/
theorem retained_wick_carrier (hP : FormalWindowPolynomial.Stmt)
    (I : FormalInput G G') (J : Finset (Leg G G')) (B : Finset G') (Y : G')
    (f : A → G) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    (e : Amb I.n) (v : G' → Amb I.n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (W : (A × Fin I.n → ℝ) → G → Amb I.n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a, i))) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin I.n) (Fin I.n) ℝ))
    let F := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W z))
    (∀ o k, k ≤ 5 → Integrable (F o k) μ) ∧
    (∀ o o' k k', k ≤ 5 → k' ≤ 5 → Integrable (fun z => F o k z * F o' k' z) μ) ∧
    ∀ j ≤ 5, (I.windowMoment J B Y j).eval (legValue e v 0) =
      -(∫ z, F Y j z ∂μ) - (1 / 2 : ℝ) * ∑ Z ∈ B, ∑ a ∈ antidiagonal j,
        ((∫ z, F Y a.1 z * F Z a.2 z ∂μ) -
          (∫ z, F Y a.1 z ∂μ) * (∫ z, F Z a.2 z ∂μ)) := by
  classical
  dsimp only
  obtain ⟨p, hp⟩ := retained_polynomial_family hP I J f hf hJ
  refine ⟨?_, ?_, ?_⟩
  · intro o k hk
    rw [← hp o k hk]
    exact (finite_noise_mean f hf I.ops.cov hC e v he hv (p o k) W hW).1
  · intro o o' k k' hk hk'
    simp_rw [← hp o k hk, ← hp o' k' hk']
    exact (finite_noise_cov f hf I.ops.cov hC e v he hv (p o k) (p o' k') W hW).1
  · intro j hj
    exact finite_window_moment I J B Y j f hf hC e v he hv p
      (fun o k hk => hp o k (hk.trans hj)) W hW

end SigmaModel.WindowRetained
