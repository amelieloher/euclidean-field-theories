module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals
public import SigmaModel.Statements.Lift.InverseLocal

/-! Locality of the scalar Gaussian homotopy for LiftUncutRange, L3950 and L4016.
The Gaussian marginal comparison uses positive covariance only. -/

public section

open MeasureTheory
namespace SigmaModel.LiftRange

open Bg

variable {I : Type} [Fintype I] [DecidableEq I]

/-- No derivative is present in a coordinate outside the read set. -/
theorem coordDeriv_zero_of_dependsOn (S : Set I) {f : (I → ℝ) → ℝ}
    (h : DependsOn f S) (z : I → ℝ)
    (i : I) (hi : i ∉ S) : coordDeriv i f z = 0 := by
  by_cases hf : DifferentiableAt ℝ f z
  · have hline : HasDerivAt (fun t : ℝ => z + t • Pi.single i 1)
        (Pi.single i 1) 0 := by
      simpa only [id_eq, zero_add, one_smul, Pi.add_def] using
        (hasDerivAt_const (x := (0 : ℝ)) z).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ)))
    have he : (fun t : ℝ => f (z + t • Pi.single i 1)) = fun _ => f z := by
      funext t
      apply h
      intro j hj
      have hne : j ≠ i := fun hji => hi (hji ▸ hj)
      simp [Pi.single_eq_of_ne hne]
    have hd := hf.hasFDerivAt
    have hb : z + (0 : ℝ) • Pi.single i (1 : ℝ) = z := by simp
    have hd' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • Pi.single i 1) :=
      hb.symm ▸ hd
    have hh : HasDerivAt (fun t : ℝ => f (z + t • Pi.single i 1))
        (coordDeriv i f z) 0 := hd'.comp_hasDerivAt 0 hline
    rw [he] at hh
    exact hh.unique (hasDerivAt_const 0 (f z))
  · simp [coordDeriv, fderiv_zero_of_not_differentiableAt hf]

/-- A Gaussian angle integral reads only the covariance marginal on the source coordinates
and the receiving coordinate. -/
theorem gaussianG0_agree (U : Finset I) {P Q : Matrix I I ℝ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) {m m' z z' : I → ℝ} {f g : (I → ℝ) → ℝ}
    (hf : Continuous f)
    (he : ∀ a b, Set.EqOn a b (U : Set I) → f a = g b)
    (hm : Set.EqOn m m' (U : Set I)) (hz : Set.EqOn z z' (U : Set I))
    (hcov : ∀ i ∈ U, ∀ j ∈ U, P i j = Q i j) (i : U) :
    gaussianG0 P m f z i = gaussianG0 Q m' g z' i := by
  let R : (I → ℝ) → U → ℝ := fun a j => a j
  have hR : Measurable R := Measurable.of_eval fun j => measurable_pi_apply j.val
  have hE : Continuous (liftZeroExtend U) := by
    apply continuous_pi
    intro j
    by_cases hj : j ∈ U
    · simpa [liftZeroExtend, hj] using (continuous_apply (⟨j, hj⟩ : U))
    · simp [liftZeroExtend, hj, continuous_const]
  have hMarg : (gaussianCoords 0 P).map R = (gaussianCoords 0 Q).map R := by
    rw [SpinContraction.centered_gaussian_marginal Subtype.val P hP,
      SpinContraction.centered_gaussian_marginal Subtype.val Q hQ]
    congr 1
    exact Matrix.ext fun j k => hcov j j.property k k.property
  unfold gaussianG0
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  let F (a : U → ℝ) := a i * f (gaussianAngle m z (liftZeroExtend U a) θ)
  have hF : Continuous F := by
    apply (continuous_apply i).mul
    apply hf.comp
    apply continuous_pi
    intro j
    unfold gaussianAngle
    exact continuous_const.add (continuous_const.mul ((continuous_apply j).comp hE))
  have h₁ (a : I → ℝ) : a i * f (gaussianAngle m z a θ) = F (R a) := by
    change _ = a i * f (gaussianAngle m z (liftZeroExtend U (R a)) θ)
    congr 1
    rw [he _ _ (Set.eqOn_refl _ _)]
    symm
    apply he
    intro j hj
    have hj' : j ∈ U := hj
    simp [R, gaussianAngle, liftZeroExtend, hj']
  have h₂ (a : I → ℝ) : a i * g (gaussianAngle m' z' a θ) = F (R a) := by
    change _ = a i * f (gaussianAngle m z (liftZeroExtend U (R a)) θ)
    congr 1
    symm
    apply he
    intro j hj
    have hj' : j ∈ U := hj
    simp [gaussianAngle, liftZeroExtend, hj', R, hm hj, hz hj]
  simp_rw [h₁, h₂]
  rw [← integral_map hR.aemeasurable hF.aestronglyMeasurable, hMarg,
    integral_map hR.aemeasurable hF.aestronglyMeasurable]

/-- If the covariance has no entry joining the receiving coordinate to the source coordinates,
the corresponding Gaussian homotopy coefficient vanishes. -/
theorem gaussianG0_zero_of_local (S : Set I) {P : Matrix I I ℝ} (hP : P.PosDef)
    (m : I → ℝ) {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (h : DependsOn f S) (z : I → ℝ) (i : I) (hi : ∀ j ∈ S, P i j = 0) :
    gaussianG0 P m f z i = 0 := by
  unfold gaussianG0
  have hd := GaussianAngleDerivative.proof P m z f hP hf i
  calc
    _ = ∫ θ in Set.Ioc 0 (Real.pi / 2), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro θ _
      change (∫ ζ, ζ i * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P) = 0
      rw [(hd.2 θ).2.2]
      have hz : ∑ j, P i j * ∫ ζ, coordDeriv j f (gaussianAngle m z ζ θ)
          ∂gaussianCoords 0 P = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ S
        · rw [hi j hj, zero_mul]
        · simp [coordDeriv_zero_of_dependsOn S h _ _ hj]
      rw [hz, mul_zero]
    _ = 0 := integral_zero _ _

end SigmaModel.LiftRange



