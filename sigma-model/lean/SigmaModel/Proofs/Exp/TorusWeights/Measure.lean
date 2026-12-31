module

public import SigmaModel.Proofs.Bg.Gauss.Measure.Affine
public import SigmaModel.Defs.Exp.Weight

/-! Finite coordinate changes in the integral of TorusSelectionIntegral (L1485, L2112). -/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SigmaModel.TorusWeightsProof

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The Gaussian law on ordinary coordinates transports with a permutation of the covariance. -/
theorem gaussian_reindex (e : I ≃ J) (P : Matrix I I ℝ) :
    MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e)
      (Bg.gaussianCoords 0 P) (Bg.gaussianCoords 0 (P.submatrix e.symm e.symm)) := by
  classical
  let A : Matrix J I ℝ := Matrix.of fun j i => if i = e.symm j then 1 else 0
  have hAz (z : I → ℝ) : A *ᵥ z = z ∘ e.symm := by
    funext j
    simp [Matrix.mulVec, dotProduct, A]
  have hAP : A * P * Aᵀ = P.submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, A,
      Matrix.of_apply, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
    simp
  let E := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
  refine ⟨E.measurable, ?_⟩
  change (Bg.gaussianCoords 0 P).map E = Bg.gaussianCoords 0 (P.submatrix e.symm e.symm)
  by_cases hp : P.PosSemidef
  · let L := (Matrix.toEuclideanLin (𝕜 := ℝ) A).toContinuousLinearMap
    have hm := Bg.GaussianAffineImage.proof (0 : EuclideanSpace ℝ I) 0 P A hp
    change (multivariateGaussian 0 P).map (fun z => 0 + L z) =
      multivariateGaussian (0 + L 0) (A * P * Aᵀ) at hm
    simp only [zero_add, map_zero, hAP] at hm
    have hI : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) := by fun_prop
    have hJ : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → J → ℝ) := by fun_prop
    unfold Bg.gaussianCoords
    rw [Measure.map_map E.measurable hI]
    have hf : E ∘ WithLp.ofLp = WithLp.ofLp ∘ L := by
      funext z
      rw [show (WithLp.ofLp ∘ L) z = A *ᵥ WithLp.ofLp z from rfl, hAz]
      funext j
      have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ)
        e (WithLp.ofLp z) (e.symm j)
      simpa [E, Function.comp_def] using he
    rw [hf, ← Measure.map_map hJ L.continuous.measurable]
    change Measure.map WithLp.ofLp ((multivariateGaussian 0 P).map (fun z => L z)) =
      Measure.map WithLp.ofLp (multivariateGaussian 0 (P.submatrix e.symm e.symm))
    rw [hm]
  · have hp' : ¬ (P.submatrix e.symm e.symm).PosSemidef :=
      fun h => hp ((Matrix.posSemidef_submatrix_equiv e.symm).mp h)
    unfold Bg.gaussianCoords
    rw [multivariateGaussian_of_not_posSemidef _ hp,
      multivariateGaussian_of_not_posSemidef _ hp']
    simp only [Measure.map_dirac]
    congr 1
    funext j
    have he := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J => ℝ) e
      (0 : I → ℝ) (e.symm j)
    simpa [E] using he

section Integral

variable {𝕜 : Type} [RCLike 𝕜]
variable {D D' A A' Z Z' : Type} [Fintype D] [Fintype D']
    [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace Z] [MeasurableSpace Z']

/-- A finite sum of nested integrals is preserved by reindexing the draws and both laws. -/
theorem sum_integral_reindex (d : D ≃ D') (a : A ≃ᵐ A') (z : Z ≃ᵐ Z')
    {μ : Measure A} {μ' : Measure A'} {ν : Measure Z} {ν' : Measure Z'}
    (ha : MeasurePreserving a μ μ') (hz : MeasurePreserving z ν ν')
    (f : D → A → Z → 𝕜) (f' : D' → A' → Z' → 𝕜)
    (hf : ∀ i x y, f' (d i) (a x) (z y) = f i x y) :
    (∑ i, ∫ x, ∫ y, f' i x y ∂ν' ∂μ') =
      ∑ i, ∫ x, ∫ y, f i x y ∂ν ∂μ := by
  symm
  apply Fintype.sum_equiv d
  intro i
  rw [← ha.integral_comp' (fun x => ∫ y, f' (d i) x y ∂ν')]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← hz.integral_comp' (f' (d i) (a x))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hf i x y).symm)

end Integral

open Classical in
/-- Reindexing the draws, fixed sites, and free Gaussian coordinates transports a guarded
selection integral when the sampled factors agree. -/
theorem weightIn_reindex {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    {G G' H H' : Type} [AddCommGroup G] [AddCommGroup G']
    [AddCommGroup H] [AddCommGroup H']
    (X : StepOn 𝕜 n G G') (Y : StepOn 𝕜 n H H')
    (B : Finset G') (B' : Finset H') (C : Finset (StepLabel G G'))
    (C' : Finset (StepLabel H H')) (V : Config G' n) (V' : Config H' n)
    (hn : 0 < n)
    (eD : (X.drawn B (StepOn.patternOf C) → Option X.g.block) ≃
      (Y.drawn B' (StepOn.patternOf C') → Option Y.g.block))
    (eF : X.fixed B (StepOn.patternOf C) ≃ Y.fixed B' (StepOn.patternOf C'))
    (eZ : X.free B (StepOn.patternOf C) ≃ Y.free B' (StepOn.patternOf C'))
    (hgood : X.GoodOutput C V ↔ Y.GoodOutput C' V')
    (hCov : ∀ x y : X.free B (StepOn.patternOf C),
      Y.matC B' (StepOn.patternOf C') (eZ x) (eZ y) = X.matC B (StepOn.patternOf C) x y)
    (hInt : ∀ σ η Z,
      let η' := MeasurableEquiv.piCongrLeft (fun _ => Sph n) eF η
      let Z' := MeasurableEquiv.piCongrLeft (fun _ => ℝ)
        (eZ.prodCongr (Equiv.refl (Fin n))) Z
      Y.integrand B' C' V' (Y.choice B' (StepOn.patternOf C') (eD σ))
        (Y.sample B' (StepOn.patternOf C') V' η' Z') =
        X.integrand B C V (X.choice B (StepOn.patternOf C) σ)
          (X.sample B (StepOn.patternOf C) V η Z)) :
    Y.weightIn B' C' V' = X.weightIn B C V := by
  classical
  unfold StepOn.weightIn
  by_cases hg : X.GoodOutput C V
  · rw [ite_eq_left hg, ite_eq_left (hgood.mp hg)]
    let e := eZ.prodCongr (Equiv.refl (Fin n))
    have hp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Sph n) eF)
        (productUnif (X.fixed B (StepOn.patternOf C)) n)
        (productUnif (Y.fixed B' (StepOn.patternOf C')) n) := by
      have := isProbabilityMeasure_sphUnif hn
      exact measurePreserving_piCongrLeft (fun _ => sphUnif n) eF
    have hZ : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)
        (X.noise n B (StepOn.patternOf C)) (Y.noise n B' (StepOn.patternOf C')) := by
      unfold StepOn.noise
      have he : Matrix.kronecker (Y.matC B' (StepOn.patternOf C'))
          (1 : Matrix (Fin n) (Fin n) ℝ) =
          (Matrix.kronecker (X.matC B (StepOn.patternOf C))
            (1 : Matrix (Fin n) (Fin n) ℝ)).submatrix e.symm e.symm := by
        ext i j
        rcases i with ⟨i, a⟩
        rcases j with ⟨j, b⟩
        change Y.matC B' (StepOn.patternOf C') i j * (1 : Matrix (Fin n) (Fin n) ℝ) a b =
          X.matC B (StepOn.patternOf C) (eZ.symm i) (eZ.symm j) *
            (1 : Matrix (Fin n) (Fin n) ℝ) a b
        have hh := hCov (eZ.symm i) (eZ.symm j)
        simpa using congrArg (· * (1 : Matrix (Fin n) (Fin n) ℝ) a b) hh
      rw [he]
      exact gaussian_reindex e _
    exact sum_integral_reindex eD _ _ hp hZ _ _ hInt
  · rw [ite_eq_right hg, ite_eq_right (mt hgood.mpr hg)]

end SigmaModel.TorusWeightsProof
