module

public import SigmaModel.Proofs.Lift.ScalarPatch.Coordinates
public import SigmaModel.Proofs.Spin.Contraction.GaussianMarginals

/-!
# Gaussian angle locality for LiftScalarPatch (L3917, L3950)
Gaussian marginalization and integration by parts retain the argument set of the source.
-/

public section

open MeasureTheory
namespace SigmaModel.LiftScalarPatch

open Bg Bg.Homotopy
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Each angle coefficient depends only on the source argument set. -/
theorem angle_depends (P : Matrix I I ℝ) (m : I → ℝ)
    {f : (I → ℝ) → ℝ} {A : Set I} (hA : DependsOn f A) (i : I) :
    DependsOn (fun z => gaussianG0 P m f z i) A := by
  intro x y hxy
  unfold gaussianG0
  apply integral_congr_ae
  refine ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun ζ => ?_)
  dsimp only
  congr 1
  apply hA
  intro j hj
  simp [gaussianAngle, hxy j hj]

/-- Gaussian integration by parts makes the angle coefficient vanish if its
covariance row vanishes at every source argument. -/
theorem angle_eq_zero {P : Matrix I I ℝ} (hP : P.PosDef) (m : I → ℝ)
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) {A : Set I} (hA : DependsOn f A)
    (i : I) (hi : ∀ j ∈ A, P i j = 0) (z : I → ℝ) :
    gaussianG0 P m f z i = 0 := by
  unfold gaussianG0
  calc
    _ = ∫ θ in Set.Ioc 0 (Real.pi / 2), (0 : ℝ) := ?_
    _ = 0 := by simp
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  dsimp only
  rw [(GaussianAngleDerivative.proof P m z f hP hf i).2 θ |>.2.2]
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  by_cases hj : j ∈ A
  · rw [hi j hj, zero_mul]
  · simp [coord_eq_zero (hf.1.differentiable (by simp)) hA hj]

/-- Restrict an angle expectation to the common marginal on the source arguments. -/
theorem angleMean_restrict {A U : Finset I} (hAU : A ⊆ U)
    {P : Matrix I I ℝ} {Q : Matrix U U ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef)
    (m : I → ℝ) (m' : U → ℝ)
    (hm : ∀ a : A, m a = m' ⟨a, hAU a.property⟩)
    (hc : ∀ a b : A, P a b = Q ⟨a, hAU a.property⟩ ⟨b, hAU b.property⟩)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) (hA : DependsOn f (A : Set I))
    (z : I → ℝ) (θ : ℝ) :
    angleMean P m z f θ =
      angleMean Q m' (fun k : U => z k) (f ∘ liftZeroExtend U) θ := by
  let j : A → U := fun a => ⟨a, hAU a.property⟩
  let p : (I → ℝ) → (A → ℝ) := fun x a => x a
  let q : (U → ℝ) → (A → ℝ) := fun x a => x (j a)
  let g : (A → ℝ) → ℝ := fun x =>
    f (liftZeroExtend A (gaussianAngle (fun a : A => m a) (fun a : A => z a) x θ))
  have hg : Continuous g := by
    change Continuous (fun x => f (liftZeroExtend A
      (gaussianAngle (fun a : A => m a) (fun a : A => z a) x θ)))
    simp_rw [← extendCLM_apply]
    apply hf.comp
    apply (extendCLM A).continuous.comp
    exact continuous_pi fun a => continuous_const.add (continuous_const.mul (continuous_apply a))
  have hp : Measurable p := measurable_pi_iff.mpr fun a => measurable_pi_apply (a : I)
  have hq : Measurable q := measurable_pi_iff.mpr fun a => measurable_pi_apply (j a)
  have he : P.submatrix (Subtype.val : A → I) Subtype.val = Q.submatrix j j := by
    ext a b
    exact hc a b
  have hmap : (gaussianCoords 0 P).map p = (gaussianCoords 0 Q).map q := by
    rw [show (gaussianCoords 0 P).map p = _ from
      SpinContraction.centered_gaussian_marginal (Subtype.val : A → I) P hP,
      show (gaussianCoords 0 Q).map q = _ from
        SpinContraction.centered_gaussian_marginal j Q hQ, he]
  unfold angleMean
  calc
    _ = ∫ x, g (p x) ∂gaussianCoords 0 P := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => hA fun a ha => ?_
      simp [p, liftZeroExtend, show a ∈ A from ha, gaussianAngle]
    _ = ∫ x, g x ∂(gaussianCoords 0 P).map p :=
      (integral_map hp.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ x, g x ∂(gaussianCoords 0 Q).map q := by rw [hmap]
    _ = ∫ x, g (q x) ∂gaussianCoords 0 Q :=
      integral_map hq.aemeasurable hg.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => hA fun a ha => ?_
      have hua := hAU ha
      simp [q, j, liftZeroExtend, show a ∈ A from ha, hua, gaussianAngle, hm ⟨a, ha⟩]

/-- Exact restriction of the angle inverse given agreement of covariance columns
and means at every source argument. -/
theorem angle_restrict {A U : Finset I} (hAU : A ⊆ U)
    {P : Matrix I I ℝ} {Q : Matrix U U ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    (m : I → ℝ) (m' : U → ℝ)
    (hm : ∀ a : A, m a = m' ⟨a, hAU a.property⟩)
    (hc : ∀ (i : U) (a : A), P i a = Q i ⟨a, hAU a.property⟩)
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (hA : DependsOn f (A : Set I))
    (z : I → ℝ) (i : U) :
    gaussianG0 P m f z i =
      gaussianG0 Q m' (f ∘ liftZeroExtend U) (fun k : U => z k) i := by
  let f' := f ∘ liftZeroExtend U
  let z' : U → ℝ := fun k => z k
  let D (j : I) := angleMean P m z (coordDeriv j f)
  let D' (j : U) := angleMean Q m' z' (coordDeriv j f')
  have hzero (j : I) (hj : j ∉ A) : D j = 0 := by
    funext θ
    simp [D, angleMean, coord_eq_zero (hf.1.differentiable (by simp)) hA hj]
  have hzero' (j : U) (hj : (j : I) ∉ A) : D' j = 0 := by
    funext θ
    simp [D', f', angleMean, coord_extend (hf.1.differentiable (by simp)),
      coord_eq_zero (hf.1.differentiable (by simp)) hA hj]
  have he (j : U) (hj : (j : I) ∈ A) : D j = D' j := by
    funext θ
    have h := angleMean_restrict hAU hP.posSemidef hQ.posSemidef m m' hm
      (fun a b => hc ⟨a, hAU a.property⟩ b)
      (jets_coordDeriv hf (j : I)).1.continuous
      (coord_depends (hf.1.differentiable (by simp)) hA (j : I)) z θ
    have hd : coordDeriv j f' = coordDeriv (j : I) f ∘ liftZeroExtend U := by
      funext x
      exact coord_extend (hf.1.differentiable (by simp)) x j
    simpa only [D, D', hd, z'] using h
  unfold gaussianG0
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  dsimp only
  rw [(GaussianAngleDerivative.proof P m z f hP hf i).2 θ |>.2.2,
    (GaussianAngleDerivative.proof Q m' z' f' hQ (jets_extend hf U) i).2 θ |>.2.2]
  congr 1
  change ∑ j, P i j * D j θ = ∑ j : U, Q i j * D' j θ
  have hsum : ∑ j, P i j * D j θ = ∑ j ∈ U, P i j * D j θ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [hzero j (fun ha => hj (hAU ha)), Pi.zero_apply, mul_zero]
  rw [hsum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : I) ∈ A
  · rw [hc i ⟨j, hj⟩, he j hj]
  · simp [hzero j hj, hzero' j hj]

end
end SigmaModel.LiftScalarPatch

