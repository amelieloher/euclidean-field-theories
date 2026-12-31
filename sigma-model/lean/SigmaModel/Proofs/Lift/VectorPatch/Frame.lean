module

public import SigmaModel.Statements.Lift.InverseLocal
public import SigmaModel.Proofs.Lift.VectorPatch.Angle

/-!
# LiftInverseFrame (L3917, L3950)

Orthogonal covariance of the Gaussian angle and the score contraction.
-/

public section

namespace SigmaModel

open Bg Bg.Homotopy LiftVectorPatchTools Matrix Finset MeasureTheory Set
open scoped Matrix

noncomputable section

namespace LiftInverseFrame

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem angle_mulVec (R : Matrix I I ℝ) (m z ζ : I → ℝ) (θ : ℝ) :
    gaussianAngle (R *ᵥ m) (R *ᵥ z) (R *ᵥ ζ) θ =
      R *ᵥ gaussianAngle m z ζ θ := by
  simp only [angle_eq, mulVec_add, mulVec_smul, mulVec_sub]

private theorem weighted_transport (P R : Matrix I I ℝ) (m z : I → ℝ)
    (hP : P.PosSemidef) (w : ℝ → ℝ) (hw : Continuous w)
    {f g : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (hg : HasPolynomialJets g)
    (hfg : ∀ x, g (R *ᵥ x) = f x) (i : I) :
    weightedAngle (R * P * Rᵀ) (R *ᵥ m) w g (R *ᵥ z) i =
      (R *ᵥ weightedAngle P m w f z) i := by
  have hmap := SpinSource.gaussianCoords_affine_image (0 : I → ℝ) 0 P R hP
  simp only [zero_add, mulVec_zero] at hmap
  have hm : Measurable (fun x : I → ℝ => R *ᵥ x) :=
    R.mulVecLin.toContinuousLinearMap.continuous.measurable
  have hmoment (θ : ℝ) :
      angleMoment (R * P * Rᵀ) (R *ᵥ m) (R *ᵥ z) g i θ =
        ∑ k, R i k * angleMoment P m z f k θ := by
    unfold angleMoment
    rw [← hmap, integral_map hm.aemeasurable]
    · simp only [angle_mulVec, hfg, mulVec, dotProduct, sum_mul]
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum]
      · apply integral_congr_ae
        exact ae_of_all _ fun x => sum_congr rfl fun k _ => by ring
      · intro k _
        exact (angle_avg_integrable P m z hf (coordinateWeight_continuous k)
          (fun _ ζ => angle_coord_weight_bound k ζ) θ).const_mul _
    · exact ((continuous_apply i).mul
        (hg.1.continuous.comp ((angle_joint_continuous _ _).comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  unfold weightedAngle
  simp_rw [hmoment, mul_sum]
  change (∫ θ in Ioc 0 (Real.pi / 2), ∑ k, w θ * (R i k *
      angleMoment P m z f k θ)) = _
  rw [integral_finsetSum]
  · simp only [mulVec, dotProduct]
    apply sum_congr rfl
    intro k _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun θ => by ring
  · intro k _
    have hc : Continuous (fun θ => w θ * (R i k * angleMoment P m z f k θ)) :=
      hw.mul (continuous_const.mul (angleMoment_continuous P m z hf k))
    exact hc.integrableOn_Ioc

private theorem score_transport (R : Matrix I I ℝ) (W : (I → ℝ) → ℝ)
    (hW : Differentiable ℝ W) (hR : Rᵀ * R = 1) (z : I → ℝ) :
    (fun i => coordDeriv i (W ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) =
      R *ᵥ (fun i => coordDeriv i W z) := by
  let L := Rᵀ.mulVecLin.toContinuousLinearMap
  have hz : L (R *ᵥ z) = z := by
    change Rᵀ *ᵥ (R *ᵥ z) = z
    rw [mulVec_mulVec, hR, one_mulVec]
  funext i
  change fderiv ℝ (W ∘ L) (R *ᵥ z) (Pi.single i 1) = _
  rw [fderiv_comp _ (hW _ ) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, hz]
  have hv : L (Pi.single i 1) = ∑ k, R i k • (Pi.single k 1 : I → ℝ) := by
    ext k
    change (Rᵀ *ᵥ Pi.single i 1) k = _
    simp [Matrix.mulVec_single, Matrix.col, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp [coordDeriv, mulVec, dotProduct]

omit [DecidableEq I] in
private theorem jets_mulVec (R : Matrix I I ℝ) (F : (I → ℝ) → I → ℝ)
    (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (j : I) :
    HasPolynomialJets (fun x => (R *ᵥ F x) j) := by
  change HasPolynomialJets (fun x => ∑ k, R j k * F x k)
  rw [show (fun x => ∑ k, R j k * F x k) =
    ∑ k, (fun x => R j k * F x k) from by funext x; simp [Finset.sum_apply]]
  exact jets_sum _ fun k _ => jets_mul (jets_const _) (hf k)

private theorem vector_transport (P R : Matrix I I ℝ) (m z : I → ℝ)
    (hP : P.PosSemidef) (hR : Rᵀ * R = 1)
    (F : (I → ℝ) → I → ℝ) (hf : ∀ i, HasPolynomialJets (fun x => F x i)) :
    Matrix.of (gaussianG1 (R * P * Rᵀ) (R *ᵥ m)
      (fun x => R *ᵥ F (Rᵀ *ᵥ x)) (R *ᵥ z)) =
      R * Matrix.of (gaussianG1 P m F z) * Rᵀ := by
  let G := fun x => R *ᵥ F (Rᵀ *ᵥ x)
  have hG (j : I) : HasPolynomialJets (fun x => G x j) :=
    jets_comp_linear Rᵀ.mulVecLin.toContinuousLinearMap (jets_mulVec R F hf j)
  have hw (i j : I) :
      weightedAngle (R * P * Rᵀ) (R *ᵥ m) Real.cos (fun x => G x j) (R *ᵥ z) i =
        ∑ a, R i a * ∑ b, R j b *
          weightedAngle P m Real.cos (fun x => F x b) z a := by
    rw [weighted_transport P R m z hP _ Real.continuous_cos
      (jets_mulVec R F hf j) (hG j) (fun x => by simp [G, mulVec_mulVec, hR])]
    simp only [mulVec, dotProduct]
    apply sum_congr rfl
    intro a _
    rw [weightedAngle_sum P m z _ Real.continuous_cos _ (fun b x => F x b) hf]
  ext i j
  change gaussianG1 _ _ G _ i j = _
  rw [gaussianG1_weighted _ _ G hG, hw, hw]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    gaussianG1_weighted _ _ _ hf, Finset.sum_mul, Finset.mul_sum, mul_sub,
    Finset.sum_sub_distrib, sub_mul]
  congr 1
  · rw [Finset.sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    ring
  · apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    ring

private theorem scalar_step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  have hsum := jets_sum univ fun i _ =>
    jets_mul (jets_coordDeriv hW i) (jets_gaussianG0 P m hf i)
  have he : spinInverseStep P m W f = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG0 P m f z i) := by
    funext z
    simp [spinInverseStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private theorem vector_step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ) (hP : P.PosDef)
    (hW : HasPolynomialJets W) (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (j : I) :
    HasPolynomialJets (fun x => liftInverseVectorStep P m W F x j) := by
  have hG := (GaussianHomotopyVector.proof P m F hP hf).2.1
  have hsum := jets_sum univ fun i _ => jets_mul (jets_coordDeriv hW i) (hG i j)
  have he : (fun x => liftInverseVectorStep P m W F x j) = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG1 P m F z i j) := by
    funext z
    simp [liftInverseVectorStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hsum

private theorem scalar_transport (P R : Matrix I I ℝ) (m z : I → ℝ)
    (hP : P.PosSemidef) (hR : Rᵀ * R = 1)
    (f : (I → ℝ) → ℝ) (hf : HasPolynomialJets f) :
    gaussianG0 (R * P * Rᵀ) (R *ᵥ m) (f ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z) =
      R *ᵥ gaussianG0 P m f z := by
  have hg : HasPolynomialJets (f ∘ fun x => Rᵀ *ᵥ x) :=
    jets_comp_linear Rᵀ.mulVecLin.toContinuousLinearMap hf
  funext i
  have h := weighted_transport P R m z hP (fun _ => 1) continuous_const hf hg
    (fun x => by rw [Function.comp_apply, mulVec_mulVec, hR, one_mulVec]) i
  rw [weightedAngle_one, show weightedAngle P m (fun _ => 1) f z =
    gaussianG0 P m f z from funext (weightedAngle_one P m f z)] at h
  exact h

private theorem scalar_step_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosSemidef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    spinInverseStep (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
      (f ∘ fun x => Rᵀ *ᵥ x) =
      spinInverseStep P m W f ∘ (fun x => Rᵀ *ᵥ x) := by
  funext x
  let z := Rᵀ *ᵥ x
  have hx : R *ᵥ z = x := by simp [z, mulVec_mulVec, hR']
  change spinInverseStep _ _ _ _ x = spinInverseStep P m W f z
  rw [← hx]
  change -((fun i => coordDeriv i (W ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) ⬝ᵥ
    gaussianG0 (R * P * Rᵀ) (R *ᵥ m) (f ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) =
      -((fun i => coordDeriv i W z) ⬝ᵥ gaussianG0 P m f z)
  rw [score_transport R W (hW.1.differentiable (by simp)) hR,
    scalar_transport P R m z hP hR f hf,
    dotProduct_mulVec, vecMul_mulVec, hR, vecMul_one]

private theorem vector_step_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosSemidef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ)
    (hW : HasPolynomialJets W) (hf : ∀ i, HasPolynomialJets (fun x => F x i)) :
    liftInverseVectorStep (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
      (fun x => R *ᵥ F (Rᵀ *ᵥ x)) =
      fun x => R *ᵥ liftInverseVectorStep P m W F (Rᵀ *ᵥ x) := by
  funext x
  let z := Rᵀ *ᵥ x
  have hx : R *ᵥ z = x := by simp [z, mulVec_mulVec, hR']
  change liftInverseVectorStep _ _ _ _ x = R *ᵥ liftInverseVectorStep P m W F z
  rw [← hx]
  change -(Matrix.vecMul
    (fun i => coordDeriv i (W ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z))
    (Matrix.of (gaussianG1 (R * P * Rᵀ) (R *ᵥ m)
      (fun x => R *ᵥ F (Rᵀ *ᵥ x)) (R *ᵥ z)))) =
    R *ᵥ (-(Matrix.vecMul (fun i => coordDeriv i W z) (Matrix.of (gaussianG1 P m F z))))
  rw [score_transport R W (hW.1.differentiable (by simp)) hR,
    vector_transport P R m z hP hR F hf, vecMul_mulVec]
  simp only [← Matrix.mul_assoc, hR, Matrix.one_mul]
  rw [← vecMul_vecMul, ← mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_neg]

private theorem scalar_iterate_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosSemidef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) (k : ℕ) :
    let T := spinInverseStep P m W
    let T' := spinInverseStep (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
    HasPolynomialJets (T^[k] f) ∧
      T'^[k] (f ∘ fun x => Rᵀ *ᵥ x) = (T^[k] f) ∘ (fun x => Rᵀ *ᵥ x) := by
  intro T T'
  induction k with
  | zero => exact ⟨hf, rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih.2]
    exact ⟨scalar_step_jets P m W _ hW ih.1,
      scalar_step_transport P R m hP hR hR' W _ hW ih.1⟩

private theorem vector_iterate_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosDef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W : (I → ℝ) → ℝ) (F : (I → ℝ) → I → ℝ)
    (hW : HasPolynomialJets W) (hf : ∀ i, HasPolynomialJets (fun x => F x i)) (k : ℕ) :
    let T := liftInverseVectorStep P m W
    let T' := liftInverseVectorStep (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
    (∀ i, HasPolynomialJets (fun x => (T^[k] F) x i)) ∧
      T'^[k] (fun x => R *ᵥ F (Rᵀ *ᵥ x)) =
        fun x => R *ᵥ (T^[k] F) (Rᵀ *ᵥ x) := by
  intro T T'
  induction k with
  | zero => exact ⟨hf, rfl⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih.2]
    exact ⟨vector_step_jets P m W _ hP hW ih.1,
      vector_step_transport P R m hP.posSemidef hR hR' W _ hW ih.1⟩

end LiftInverseFrame

theorem LiftInverseFrame.proof : LiftInverseFrame.Stmt := by
  intro I _ _ P R m W f F hP hR' hR hW hf hF J z warp P' m' F'
  have hs k := LiftInverseFrame.scalar_iterate_transport P R m hP.posSemidef
    hR hR' W f hW hf k
  have hv k := LiftInverseFrame.vector_iterate_transport P R m hP hR hR' W F hW hF k
  constructor
  · funext i
    unfold liftInverseScalar spinInverse
    change (∑ k ∈ range (J + 1), gaussianG0 P' m'
      ((spinInverseStep P' m' (W ∘ warp))^[k] (f ∘ warp)) (R *ᵥ z) i) = _
    simp only [show (fun j => ∑ k ∈ range (J + 1),
      gaussianG0 P m ((spinInverseStep P m W)^[k] f) z j) =
      ∑ k ∈ range (J + 1), gaussianG0 P m ((spinInverseStep P m W)^[k] f) z
      from by funext j; simp [Finset.sum_apply]]
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro k _
    rw [(hs k).2]
    exact congrFun (LiftInverseFrame.scalar_transport P R m z hP.posSemidef hR
      _ (hs k).1) i
  · unfold liftInverseVector
    have hsum (Q : Matrix I I ℝ) (a : I → ℝ) (T : (I → ℝ) → I → ℝ)
        (V : (I → ℝ) → ℝ) (x : I → ℝ) :
        Matrix.of (fun i j => ∑ k ∈ range (J + 1),
          gaussianG1 Q a ((liftInverseVectorStep Q a V)^[k] T) x i j) =
        ∑ k ∈ range (J + 1), Matrix.of
          (gaussianG1 Q a ((liftInverseVectorStep Q a V)^[k] T) x) := by
      ext i j
      simp [Matrix.sum_apply]
    rw [hsum, hsum, Matrix.mul_sum, Matrix.sum_mul]
    apply sum_congr rfl
    intro k _
    rw [(hv k).2]
    exact LiftInverseFrame.vector_transport P R m z hP.posSemidef hR _ (hv k).1

end
end SigmaModel
