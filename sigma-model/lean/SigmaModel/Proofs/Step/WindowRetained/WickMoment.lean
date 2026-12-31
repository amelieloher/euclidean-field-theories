module

public import SigmaModel.Proofs.Step.WindowRetained.NoiseRelabel
public import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval
public import SigmaModel.Proofs.Step.WindowRetained.PolynomialMean
public import SigmaModel.Proofs.Step.Expectation.Gaussian

/-! Exact finite Gaussian moments for LowWindowRetainedBound, L2038–L2048. -/

public section

namespace SigmaModel.WindowRetained

open MeasureTheory

variable {A X Y : Type} {n : ℕ}

/-- Evaluation of a relabeled polynomial reads the corresponding smaller noise field. -/
theorem eval_noiseMap (f : A → X) (e : Amb n) (v : Y → Amb n) (w : X → Amb n)
    (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) :
    (MvPolynomial.rename (noiseLetterMap f) p).eval (letterEval (legValue e v w)) =
      p.eval (letterEval (legValue e v (w ∘ f))) := by
  have heval : letterEval (legValue e v w) ∘ noiseLetterMap f =
      letterEval (legValue e v (w ∘ f)) := by
    funext s
    induction s using Sym2.ind with
    | _ a b =>
      cases a <;> cases b <;> simp [letterEval, noiseLetterMap, noiseLegMap, legValue]
  rw [MvPolynomial.eval_rename, heval]

variable [Fintype A] [DecidableEq A]

/-- A polynomial relabeled from a finite noise carrier can be integrated against its
Gaussian marginal. Outside the carrier the noise field may be arbitrary. -/
theorem finite_noise_mean (f : A → X) (hf : Function.Injective f)
    (C : X → X → ℝ) (hC : (Matrix.of fun a b : A => C (f a) (f b)).PosSemidef)
    (e : Amb n) (v : Y → Amb n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p : MvPolynomial (Sym2 (Leg A Y)) ℝ) (W : (A × Fin n → ℝ) → X → Amb n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a, i))) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => C (f a) (f b)) (1 : Matrix (Fin n) (Fin n) ℝ))
    let P := (MvPolynomial.rename (noiseLetterMap f) p : Gram X Y)
    Integrable (fun z => Gram.eval P (legValue e v (W z))) μ ∧
      (∫ z, Gram.eval P (legValue e v (W z)) ∂μ) =
        (gramMean n C P).eval (legValue e v 0) := by
  dsimp only
  let C' : Matrix A A ℝ := Matrix.of fun a b => C (f a) (f b)
  have h := FormalExpectation.proof n A Y C' hC e v he hv p
  dsimp only at h
  have hval (z : A × Fin n → ℝ) : W z ∘ f = fun a => WithLp.toLp 2 fun i => z (a, i) :=
    funext (hW z)
  simp_rw [eval_polynomial, eval_noiseMap, hval]
  refine ⟨h.1, ?_⟩
  rw [h.2, gramMean_polynomial, ← polyMean_noiseMap f hf C n p, eval_polynomial, eval_noiseMap]
  rfl

/-- The finite covariance is the heat mean of a product minus the product of heat means. -/
theorem finite_noise_cov (f : A → X) (hf : Function.Injective f)
    (C : X → X → ℝ) (hC : (Matrix.of fun a b : A => C (f a) (f b)).PosSemidef)
    (e : Amb n) (v : Y → Amb n) (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0)
    (p q : MvPolynomial (Sym2 (Leg A Y)) ℝ) (W : (A × Fin n → ℝ) → X → Amb n)
    (hW : ∀ z a, W z (f a) = WithLp.toLp 2 (fun i => z (a, i))) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker
      (Matrix.of fun a b : A => C (f a) (f b)) (1 : Matrix (Fin n) (Fin n) ℝ))
    let P := (MvPolynomial.rename (noiseLetterMap f) p : Gram X Y)
    let Q := (MvPolynomial.rename (noiseLetterMap f) q : Gram X Y)
    let F := fun z => Gram.eval P (legValue e v (W z))
    let H := fun z => Gram.eval Q (legValue e v (W z))
    Integrable (fun z => F z * H z) μ ∧
      ((∫ z, F z * H z ∂μ) - (∫ z, F z ∂μ) * (∫ z, H z ∂μ)) =
        (gramCov n C P Q).eval (legValue e v 0) := by
  dsimp only
  have hp := finite_noise_mean f hf C hC e v he hv p W hW
  have hq := finite_noise_mean f hf C hC e v he hv q W hW
  have hpq := finite_noise_mean f hf C hC e v he hv (p * q) W hW
  dsimp only at hp hq hpq
  let P := MvPolynomial.rename (noiseLetterMap f) p
  let Q := MvPolynomial.rename (noiseLetterMap f) q
  have hprod (φ : Leg X Y → Amb n) : Gram.eval ((P * Q : MvPolynomial _ ℝ) :
      Gram X Y) φ = Gram.eval (P : Gram X Y) φ * Gram.eval (Q : Gram X Y) φ := by
    simp only [eval_polynomial, map_mul]
  dsimp [P, Q] at hprod
  simp only [map_mul] at hpq
  simp_rw [hprod] at hpq
  refine ⟨hpq.1, ?_⟩
  rw [hpq.2, hp.2, hq.2]
  change _ = (gramCov n C (P : Gram X Y) (Q : Gram X Y)).eval _
  have hsub (p q : MvPolynomial (Sym2 (Leg X Y)) ℝ) :
      ((p - q : MvPolynomial (Sym2 (Leg X Y)) ℝ) : Gram X Y) =
        (p : Gram X Y) - (q : Gram X Y) :=
    MvPolynomial.coeToMvPowerSeries.ringHom.map_sub p q
  unfold gramCov
  rw [← MvPolynomial.coe_mul, gramMean_polynomial, gramMean_polynomial,
    gramMean_polynomial, ← MvPolynomial.coe_mul, ← hsub]
  simp only [eval_polynomial, map_sub, map_mul]

end SigmaModel.WindowRetained
