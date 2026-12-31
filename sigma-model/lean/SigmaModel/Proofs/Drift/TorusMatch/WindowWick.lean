module

public import SigmaModel.Proofs.Step.WindowRetained.WickMoment
import SigmaModel.Proofs.Step.WindowRetained.NoiseCarrier
import SigmaModel.Proofs.Step.WindowRetained.WickWindow
import SigmaModel.Proofs.Step.WindowPolynomial.Polynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Wick evaluation on a shared finite noise carrier, L2231–L2238

Finite retained Gram series are ordinary Gaussian polynomials on the
same noise coordinates whenever their covariance restrictions agree.
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical MeasureTheory WindowRetained

variable {A X Y : Type} [Fintype A] [DecidableEq A]
  [AddCommGroup X] [AddCommGroup Y]

/-- All deterministic output sites can be retained while the noise
coordinates are read from one finite carrier. -/
theorem retained_mean (I : FormalInput X Y) (J : Finset (Leg X Y))
    (f : A → X) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    {n : ℕ} (e : Amb n) (v : Y → Amb n) (he : ‖e‖ = 1)
    (hv : ∀ y, inner ℝ e (v y) = 0)
    (W : (A × Fin n → ℝ) → X → Amb n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a,i)))
    (o : Y) (j : ℕ) (hj : j ≤ 5) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin n) (Fin n) ℝ))
    let F := (I.term j o).inWindow J
    Integrable (fun z => F.eval (legValue e v (W z))) μ ∧
      (∫ z, F.eval (legValue e v (W z)) ∂μ) =
        (gramMean n I.ops.cov F).eval (legValue e v 0) := by
  obtain ⟨p,hp⟩ := retained_polynomial_family FormalWindowPolynomial.proof I J f hf hJ
  have h := finite_noise_mean f hf I.ops.cov hC e v he hv (p o j) W hW
  dsimp only at h ⊢
  rwa [hp o j hj] at h

/-- Products of retained terms use the same carrier. Wick covariance removes
the product of the two mean values. -/
theorem retained_cov (I : FormalInput X Y) (J : Finset (Leg X Y))
    (f : A → X) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    {n : ℕ} (e : Amb n) (v : Y → Amb n) (he : ‖e‖ = 1)
    (hv : ∀ y, inner ℝ e (v y) = 0)
    (W : (A × Fin n → ℝ) → X → Amb n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a,i)))
    (o o' : Y) (j k : ℕ) (hj : j ≤ 5) (hk : k ≤ 5) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin n) (Fin n) ℝ))
    let F := (I.term j o).inWindow J
    let H := (I.term k o').inWindow J
    let a := fun z => F.eval (legValue e v (W z))
    let b := fun z => H.eval (legValue e v (W z))
    Integrable (fun z => a z * b z) μ ∧
      ((∫ z, a z * b z ∂μ) - (∫ z, a z ∂μ) * (∫ z, b z ∂μ)) =
        (gramCov n I.ops.cov F H).eval (legValue e v 0) := by
  obtain ⟨p,hp⟩ := retained_polynomial_family FormalWindowPolynomial.proof I J f hf hJ
  have h := finite_noise_cov f hf I.ops.cov hC e v he hv (p o j) (p o' k) W hW
  dsimp only at h ⊢
  rwa [hp o j hj, hp o' k hk] at h

/-- The complete finite-window cumulant is the corresponding sum of
one shared Gaussian mean and connected covariances. -/
theorem windowed_moment_eval (I : FormalInput X Y) (J : Finset (Leg X Y))
    (S : Finset Y) (y : Y) (j : ℕ) (hj : j ≤ 5)
    (f : A → X) (hf : Function.Injective f)
    (hJ : ∀ x, Leg.noise x ∈ J → x ∈ Set.range f)
    (hC : (Matrix.of fun a b : A => I.ops.cov (f a) (f b)).PosSemidef)
    {n : ℕ} (hn : I.n = n) (e : Amb n) (v : Y → Amb n) (he : ‖e‖ = 1)
    (hv : ∀ y, inner ℝ e (v y) = 0)
    (W : (A × Fin n → ℝ) → X → Amb n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a,i))) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => I.ops.cov (f a) (f b)) (1 : Matrix (Fin n) (Fin n) ℝ))
    let F := fun o k z => ((I.term k o).inWindow J).eval (legValue e v (W z))
    (I.windowMoment J S y j).eval (legValue e v 0) =
      -(∫ z, F y j z ∂μ) - (1 / 2 : ℝ) * ∑ Z ∈ S, ∑ a ∈ Finset.antidiagonal j,
        ((∫ z, F y a.1 z * F Z a.2 z ∂μ) -
          (∫ z, F y a.1 z ∂μ) * (∫ z, F Z a.2 z ∂μ)) := by
  subst n
  obtain ⟨p,hp⟩ := retained_polynomial_family FormalWindowPolynomial.proof I J f hf hJ
  exact finite_window_moment I J S y j f hf hC e v he hv p
    (fun o k hk => hp o k (hk.trans hj)) W hW

end SigmaModel.DriftTorusMatch
