module

public import SigmaModel.Proofs.Step.Evaluation.DegreeBounds
public import SigmaModel.Proofs.Step.WindowPolynomial.FiniteCoefficients
public import SigmaModel.Proofs.Step.WindowRetained.WickWindow
import SigmaModel.Proofs.Step.FormalContraction.Jets

/-!
# Wick means of finite Step coefficients, L2231–2236 and L2298–2300.
On finite sites the bounded-degree coefficients are polynomials, so the
finite Gaussian expectation and covariance formulas apply directly.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open StepEvaluation WindowPolynomial WindowRetained MeasureTheory

noncomputable section

theorem finite_leg {X Y : Type} [Finite X] [Finite Y] : Finite (Leg X Y) := by
  let f : Unit ⊕ (Y ⊕ X) → Leg X Y :=
    Sum.elim (fun _ => Leg.pole) (Sum.elim Leg.out Leg.noise)
  apply Finite.of_surjective f
  intro a
  cases a with
  | pole => exact ⟨Sum.inl (), rfl⟩
  | out y => exact ⟨Sum.inr (Sum.inl y), rfl⟩
  | noise x => exact ⟨Sum.inr (Sum.inr x), rfl⟩

/-- Finite variables and a degree bound give a genuine polynomial. -/
theorem polynomial_of_degree {A : Type} [Finite A] {k : ℕ}
    (F : MvPowerSeries A ℝ) (h : LetterDegree k F) :
    ∃ p : MvPolynomial A ℝ, (p : MvPowerSeries A ℝ) = F := by
  classical
  let := Fintype.ofFinite A
  let b : A →₀ ℕ := ∑ a : A, Finsupp.single a k
  have hb (a : A) : b a = k := by simp [b]
  apply exists_polynomial_of_coeff_le F b
  intro m hm a
  rw [hb]
  have hd : m.sum (fun _ k => k) ≤ k := le_of_not_gt fun hn => hm (h m hn)
  by_cases ha : a ∈ m.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hd
  · simp [Finsupp.notMem_support_iff.mp ha]

theorem term_polynomial {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] (I : FormalInput X Y) (j : ℕ) (y : Y) :
    ∃ p : MvPolynomial (Sym2 (Leg X Y)) ℝ, (p : Gram X Y) = I.term j y := by
  let := finite_leg (X := X) (Y := Y)
  apply polynomial_of_degree
  exact exponent_degree I y (j+2)

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] (I : FormalInput X Y)
    (e : Amb I.n) (v : Y → Amb I.n)

def noiseLegs (z : X × Fin I.n → ℝ) : Leg X Y → Amb I.n :=
  legValue e v (fun x => WithLp.toLp 2 fun i => z (x,i))

def noiseLaw : Measure (X × Fin I.n → ℝ) :=
  Bg.gaussianCoords 0 (Matrix.kronecker (Matrix.of I.ops.cov)
    (1 : Matrix (Fin I.n) (Fin I.n) ℝ))

theorem term_mean (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) (j : ℕ) (y : Y) :
    Integrable (fun z => (I.term j y).eval (noiseLegs I e v z)) (noiseLaw I) ∧
      (∫ z, (I.term j y).eval (noiseLegs I e v z) ∂noiseLaw I) =
        (I.avgNoise (I.term j y)).eval (legValue e v 0) := by
  obtain ⟨p, hp⟩ := term_polynomial I j y
  have h := FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv p
  dsimp only at h
  rw [← hp, FormalInput.avgNoise, gramMean_polynomial]
  simp only [eval_polynomial]
  exact h

theorem term_cov (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) (y z : Y) :
    let f (y : Y) (z : X × Fin I.n → ℝ) :=
      (I.term 2 y).eval (noiseLegs I e v z)
    Integrable (fun w => f y w * f z w) (noiseLaw I) ∧
      ((∫ w, f y w * f z w ∂noiseLaw I) -
        (∫ w, f y w ∂noiseLaw I) * (∫ w, f z w ∂noiseLaw I)) =
      (gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z)).eval (legValue e v 0) := by
  dsimp only
  obtain ⟨p,hp⟩ := term_polynomial I 2 y
  obtain ⟨q,hq⟩ := term_polynomial I 2 z
  rw [← hp, ← hq, gramCov_polynomial]
  have h₁ := FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv p
  have h₂ := FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv q
  have h₃ := FormalExpectation.proof I.n X Y (Matrix.of I.ops.cov) hC e v he hv (p * q)
  dsimp only at h₁ h₂ h₃
  simp only [map_mul] at h₃
  simp only [eval_polynomial, map_sub, map_mul]
  refine ⟨h₃.1, ?_⟩
  unfold noiseLegs noiseLaw
  rw [h₃.2, h₁.2, h₂.2]
  rfl

/-- The total formal second coefficient is minus the Gaussian mean. -/
theorem second_total (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) :
    (∑ y, (I.second y).eval (legValue e v 0)) =
      -(∫ z, ∑ y, (I.term 2 y).eval (noiseLegs I e v z) ∂noiseLaw I) := by
  classical
  rw [integral_finsetSum _ (fun y _ => (term_mean I e v hC he hv 2 y).1), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  obtain ⟨p,hp⟩ := term_polynomial I 2 y
  rw [(term_mean I e v hC he hv 2 y).2]
  unfold FormalInput.second FormalInput.avgNoise
  rw [← hp, gramMean_polynomial]
  rw [← show ((-polyMean I.n I.ops.cov p : MvPolynomial _ ℝ) : Gram X Y) =
    -(polyMean I.n I.ops.cov p : Gram X Y) from
      (MvPolynomial.coeToMvPowerSeries.ringHom : 
        MvPolynomial (Sym2 (Leg X Y)) ℝ →+* Gram X Y).map_neg _]
  simp only [eval_polynomial, map_neg]

/-- The total fourth coefficient is minus the mean and half the connected second moment. -/
theorem fourth_total (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) :
    let f (j : ℕ) (z : X × Fin I.n → ℝ) :=
      ∑ y, (I.term j y).eval (noiseLegs I e v z)
    (∑ y, (I.fourth y).eval (legValue e v 0)) =
      -(∫ z, f 4 z ∂noiseLaw I) -
      ((∫ z, f 2 z ^ 2 ∂noiseLaw I) - (∫ z, f 2 z ∂noiseLaw I)^2)/2 := by
  classical
  dsimp only
  choose p hp using fun j y => term_polynomial I j y
  let cov (y z : Y) := polyMean I.n I.ops.cov (p 2 y * p 2 z) -
    polyMean I.n I.ops.cov (p 2 y) * polyMean I.n I.ops.cov (p 2 z)
  let f (j : ℕ) (y : Y) (z : X × Fin I.n → ℝ) := (I.term j y).eval (noiseLegs I e v z)
  have hcov (y z : Y) : gramCov I.n I.ops.cov (I.term 2 y) (I.term 2 z) =
      (cov y z : Gram X Y) := by rw [← hp, ← hp, gramCov_polynomial]
  have hfour (y : Y) : I.fourth y =
      ((-polyMean I.n I.ops.cov (p 4 y) - (1/2 : ℝ) • ∑ z, cov y z :
         MvPolynomial (Sym2 (Leg X Y)) ℝ) : Gram X Y) := by
    unfold FormalInput.fourth FormalInput.avgNoise
    rw [← hp 4 y, gramMean_polynomial]
    rw [FormalContraction.gramSum_finset _ Finset.univ (by simp)]
    simp_rw [hcov]
    let L : MvPolynomial (Sym2 (Leg X Y)) ℝ →+* Gram X Y :=
      MvPolynomial.coeToMvPowerSeries.ringHom
    change -L (polyMean I.n I.ops.cov (p 4 y)) - (1/2 : ℝ) • ∑ z, L (cov y z) = _
    rw [← map_sum L]
    simp only [← L.map_neg]
    rfl
  have hf (j : ℕ) (y : Y) :
      (polyMean I.n I.ops.cov (p j y)).eval (letterEval (legValue e v 0)) =
        ∫ z, f j y z ∂noiseLaw I := by
    rw [← eval_polynomial, ← gramMean_polynomial, hp]
    exact (term_mean I e v hC he hv j y).2.symm
  have hcv (y z : Y) : (cov y z).eval (letterEval (legValue e v 0)) =
      (∫ w, f 2 y w * f 2 z w ∂noiseLaw I) -
      (∫ w, f 2 y w ∂noiseLaw I) * (∫ w, f 2 z w ∂noiseLaw I) := by
    rw [← eval_polynomial, ← hcov]
    exact (term_cov I e v hC he hv y z).2.symm
  simp only [hfour, eval_polynomial, map_sub, map_neg, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, map_sum, hf, hcv]
  change _ = -(∫ z, ∑ y, f 4 y z ∂noiseLaw I) -
    ((∫ z, (∑ y, f 2 y z)^2 ∂noiseLaw I) - (∫ z, ∑ y, f 2 y z ∂noiseLaw I)^2)/2
  rw [integral_finsetSum _ (fun y _ => (term_mean I e v hC he hv 4 y).1),
    integral_finsetSum _ (fun y _ => (term_mean I e v hC he hv 2 y).1)]
  rw [pow_two, Finset.sum_mul_sum]
  have hsq (w : X × Fin I.n → ℝ) : (∑ y, f 2 y w)^2 =
      ∑ y, ∑ z, f 2 y w * f 2 z w := by rw [pow_two, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun z _ =>
    (term_cov I e v hC he hv y z).1))]
  simp_rw [integral_finsetSum _ (fun z _ => (term_cov I e v hC he hv _ z).1)]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
  dsimp only [f]
  ring

end

theorem second_total_dim {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] (I : FormalInput X Y) {n : ℕ} (hn : I.n = n)
    (e : Amb n) (v : Y → Amb n) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker (Matrix.of I.ops.cov)
      (1 : Matrix (Fin n) (Fin n) ℝ))
    (∑ y, (I.second y).eval (legValue e v 0)) =
      -(∫ z, ∑ y, (I.term 2 y).eval
        (legValue e v (fun x => WithLp.toLp 2 fun i => z (x,i))) ∂μ) := by
  subst n
  exact second_total I e v hC he hv

theorem fourth_total_dim {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [AddCommGroup X] [AddCommGroup Y] (I : FormalInput X Y) {n : ℕ} (hn : I.n = n)
    (e : Amb n) (v : Y → Amb n) (hC : (Matrix.of I.ops.cov).PosSemidef)
    (he : ‖e‖ = 1) (hv : ∀ y, inner ℝ e (v y) = 0) :
    let μ := Bg.gaussianCoords 0 (Matrix.kronecker (Matrix.of I.ops.cov)
      (1 : Matrix (Fin n) (Fin n) ℝ))
    let f (j : ℕ) (z : X × Fin n → ℝ) :=
      ∑ y, (I.term j y).eval (legValue e v (fun x => WithLp.toLp 2 fun i => z (x,i)))
    (∑ y, (I.fourth y).eval (legValue e v 0)) =
      -(∫ z, f 4 z ∂μ) -
      ((∫ z, f 2 z^2 ∂μ) - (∫ z, f 2 z ∂μ)^2)/2 := by
  subst n
  exact fourth_total I e v hC he hv

end SigmaModel.DriftFoldedJets

