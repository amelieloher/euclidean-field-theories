module

public import SigmaModel.Proofs.Lift.VectorPatch.Frame
public import SigmaModel.Proofs.Lift.Gaussian.ScalarSeries
public import SigmaModel.Proofs.Spin.Source.DeterministicGaussian

/-!
# Orthogonal transport of the scalar inverse mean and residual
For LiftJointDivergence, L4050–L4056, using the common frame of L3881.
The gradient and scalar iterate arguments adapt Lift/VectorPatch/Frame.lean
of the same SigmaModel library.
-/

public section

open scoped Matrix
namespace SigmaModel.LiftJointDivergenceProof

open Bg Matrix MeasureTheory LiftVectorPatchTools

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem grad_transport (R : Matrix I I ℝ) (W : (I → ℝ) → ℝ)
    (hW : Differentiable ℝ W) (hR : Rᵀ * R = 1) (z : I → ℝ) :
    (fun i => coordDeriv i (W ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) =
      R *ᵥ (fun i => coordDeriv i W z) := by
  let L := Rᵀ.mulVecLin.toContinuousLinearMap
  have hz : L (R *ᵥ z) = z := by
    change Rᵀ *ᵥ (R *ᵥ z) = z
    rw [mulVec_mulVec, hR, one_mulVec]
  funext i
  change fderiv ℝ (W ∘ L) (R *ᵥ z) (Pi.single i 1) = _
  rw [fderiv_comp _ (hW _) L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, hz]
  have hv : L (Pi.single i 1) = ∑ k, R i k • (Pi.single k 1 : I → ℝ) := by
    ext k
    change (Rᵀ *ᵥ Pi.single i 1) k = _
    simp [Matrix.mulVec_single, Matrix.col, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp [coordDeriv, mulVec, dotProduct]

private theorem step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  have hsum := Bg.Homotopy.jets_sum Finset.univ fun i _ =>
    Bg.Homotopy.jets_mul (Bg.Homotopy.jets_coordDeriv hW i)
      (Bg.Homotopy.jets_gaussianG0 P m hf i)
  have he : spinInverseStep P m W f = (fun _ => (-1 : ℝ)) *
      ∑ i, (coordDeriv i W * fun z => gaussianG0 P m f z i) := by
    funext z
    simp [spinInverseStep, Finset.sum_apply]
  rw [he]
  exact Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _) hsum

private theorem step_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosDef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    spinInverseStep (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
      (f ∘ fun x => Rᵀ *ᵥ x) =
      spinInverseStep P m W f ∘ (fun x => Rᵀ *ᵥ x) := by
  funext x
  let z := Rᵀ *ᵥ x
  have hx : R *ᵥ z = x := by simp [z, mulVec_mulVec, hR']
  change spinInverseStep _ _ _ _ x = spinInverseStep P m W f z
  rw [← hx]
  have hG := (LiftInverseFrame.proof P R m W f (fun _ _ => 0)
    hP hR' hR hW hf (fun _ => Bg.Homotopy.jets_const 0) 0 z).1
  have hzero (Q : Matrix I I ℝ) (a : I → ℝ) (V g : (I → ℝ) → ℝ) (y : I → ℝ) :
      spinInverse Q a V g 0 y = gaussianG0 Q a g y := by
    funext i
    simp [spinInverse]
  change spinInverse (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
    (f ∘ fun x => Rᵀ *ᵥ x) 0 (R *ᵥ z) = R *ᵥ spinInverse P m W f 0 z at hG
  rw [hzero, hzero] at hG
  change -((fun i => coordDeriv i (W ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) ⬝ᵥ
    gaussianG0 (R * P * Rᵀ) (R *ᵥ m) (f ∘ fun x => Rᵀ *ᵥ x) (R *ᵥ z)) =
      -((fun i => coordDeriv i W z) ⬝ᵥ gaussianG0 P m f z)
  rw [grad_transport R W (hW.1.differentiable (by simp)) hR, hG,
    dotProduct_mulVec, vecMul_mulVec, hR, vecMul_one]

/-- Under an orthogonal change of coordinates each scalar perturbation iterate
is transported by precomposition. -/
theorem scalar_iterate_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosDef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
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
    exact ⟨step_jets P m hW ih.1, step_transport P R m hP hR hR' W _ hW ih.1⟩

/-- The output-only mean of the scalar inverse is independent of an orthogonal frame. -/
theorem inverseMean_transport (P R : Matrix I I ℝ) (m : I → ℝ)
    (hP : P.PosDef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) (J : ℕ) :
    liftInverseMean (R * P * Rᵀ) (R *ᵥ m) (W ∘ fun x => Rᵀ *ᵥ x)
      (f ∘ fun x => Rᵀ *ᵥ x) J = liftInverseMean P m W f J := by
  have hmap := SpinSource.gaussianCoords_affine_image m (0 : I → ℝ) P R hP.posSemidef
  simp only [zero_add] at hmap
  unfold liftInverseMean
  simp_rw [(scalar_iterate_transport P R m hP hR hR' W f hW hf _).2]
  have hm : Measurable (fun z : I → ℝ => R *ᵥ z) :=
    R.mulVecLin.toContinuousLinearMap.continuous.measurable
  rw [← hmap, integral_map hm.aemeasurable]
  · apply integral_congr_ae
    exact ae_of_all _ fun z => by simp [Function.comp_apply, mulVec_mulVec, hR]
  · refine (continuous_finsetSum _ fun k _ => ?_).aestronglyMeasurable
    exact (scalar_iterate_transport P R m hP hR hR' W f hW hf k).1.1.continuous.comp
      Rᵀ.mulVecLin.toContinuousLinearMap.continuous

/-- The scalar inverse residual is invariant under an orthogonal change of coordinates. -/
theorem residual_transport (P H R : Matrix I I ℝ) (m linear : I → ℝ)
    (hP : P.PosDef) (hR : Rᵀ * R = 1) (hR' : R * Rᵀ = 1)
    (W f : (I → ℝ) → ℝ) (hW : HasPolynomialJets W) (hf : HasPolynomialJets f)
    (J : ℕ) (z : I → ℝ) :
    let P' := R * P * Rᵀ
    let H' := R * H * Rᵀ
    let m' := R *ᵥ m
    let l' := R *ᵥ linear
    let warp := fun x => Rᵀ *ᵥ x
    let score := fun y i => (H *ᵥ y) i + linear i + coordDeriv i W y
    let score' := fun y i => (H' *ᵥ y) i + l' i + coordDeriv i (W ∘ warp) y
    f (warp (R *ᵥ z)) -
        coordDiv score' (liftInverseScalar P' m' (W ∘ warp) (f ∘ warp) J) (R *ᵥ z) -
        liftInverseMean P' m' (W ∘ warp) (f ∘ warp) J =
      f z - coordDiv score (liftInverseScalar P m W f J) z - liftInverseMean P m W f J := by
  intro P' H' m' l' warp score score'
  have hz : warp (R *ᵥ z) = z := by simp [warp, mulVec_mulVec, hR]
  have hP' : P'.PosDef := by
    have hinj : Function.Injective Rᵀ.mulVec := by
      intro x y h
      have he := congrArg R.mulVec h
      simpa [mulVec_mulVec, hR'] using he
    simpa [P', Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.conjTranspose_mul_mul_same hinj
  have hW' : HasPolynomialJets (W ∘ warp) :=
    jets_comp_linear Rᵀ.mulVecLin.toContinuousLinearMap hW
  have hf' : HasPolynomialJets (f ∘ warp) :=
    jets_comp_linear Rᵀ.mulVecLin.toContinuousLinearMap hf
  have h₀ := (LiftScalarSeries.proof P H m linear W f J hP hW hf).2.2 z
  have h₁ := (LiftScalarSeries.proof P' H' m' l' (W ∘ warp) (f ∘ warp)
    J hP' hW' hf').2.2 (R *ᵥ z)
  change f z - coordDiv score (liftInverseScalar P m W f J) z = _ at h₀
  change f (warp (R *ᵥ z)) -
    coordDiv score' (liftInverseScalar P' m' (W ∘ warp) (f ∘ warp) J) (R *ᵥ z) = _ at h₁
  rw [h₀, h₁]
  have ht := congrFun (scalar_iterate_transport P R m hP hR hR' W f hW hf (J+1)).2
    (R *ᵥ z)
  change ((spinInverseStep P' m' (W ∘ warp))^[J+1] (f ∘ warp)) (R *ᵥ z) =
    ((spinInverseStep P m W)^[J+1] f) (warp (R *ᵥ z)) at ht
  rw [hz] at ht
  rw [ht]
  have hU := (LiftInverseFrame.proof P R m W f (fun _ _ => 0)
    hP hR' hR hW hf (fun _ => Bg.Homotopy.jets_const 0) J z).1
  change liftInverseScalar P' m' (W ∘ warp) (f ∘ warp) J (R *ᵥ z) =
    R *ᵥ liftInverseScalar P m W f J z at hU
  have hi : P'⁻¹ = R * P⁻¹ * Rᵀ := by
    apply Matrix.inv_eq_left_inv
    simp only [P', Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ R, hR, one_mul]
    rw [← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul _ hP.det_pos.ne'.isUnit,
      one_mul, hR']
  have hs : gaussianScore m' P' (R *ᵥ z) = R *ᵥ gaussianScore m P z := by
    unfold gaussianScore
    rw [hi]
    simp only [m', ← Matrix.mulVec_sub, mulVec_mulVec, Matrix.mul_assoc, hR, mul_one]
  have hlin : H' *ᵥ (R *ᵥ z) + l' = R *ᵥ (H *ᵥ z + linear) := by
    simp only [H', l', Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hR, mul_one]
  have hd : H' *ᵥ (R *ᵥ z) + l' - gaussianScore m' P' (R *ᵥ z) =
      R *ᵥ (H *ᵥ z + linear - gaussianScore m P z) := by
    rw [hlin, hs, Matrix.mulVec_sub]
  have he : (H' *ᵥ (R *ᵥ z) + l' - gaussianScore m' P' (R *ᵥ z)) ⬝ᵥ
      liftInverseScalar P' m' (W ∘ warp) (f ∘ warp) J (R *ᵥ z) =
      (H *ᵥ z + linear - gaussianScore m P z) ⬝ᵥ liftInverseScalar P m W f J z := by
    rw [hd, hU, dotProduct_mulVec, vecMul_mulVec, hR, vecMul_one]
  simp only [dotProduct, Pi.sub_apply] at he
  rw [he]
  ring

end

end SigmaModel.LiftJointDivergenceProof
