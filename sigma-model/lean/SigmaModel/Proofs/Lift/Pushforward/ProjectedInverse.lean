module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
public import SigmaModel.Defs.Lift.Gaussian

/-! The finite Gaussian inverse on a projected coordinate space, L3877 and L4050. -/

public section

open scoped Matrix
open MeasureTheory Matrix
namespace SigmaModel.LiftPushforward

open Bg Bg.Homotopy

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def grad (f : (I → ℝ) → ℝ) (z : I → ℝ) : I → ℝ :=
  fun i => coordDeriv i f z

private theorem gradient_project (T : Matrix I I ℝ) (ht : Tᵀ = T) (hi : T * T = T)
    {f : (I → ℝ) → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ z, f (T *ᵥ z) = f z) (z : I → ℝ) :
    grad f (T *ᵥ z) = grad f z ∧ T *ᵥ grad f z = grad f z := by
  let L := T.mulVecLin.toContinuousLinearMap
  have he : f ∘ L = f := funext h
  have hgrad (z : I → ℝ) : grad f z = T *ᵥ grad f (T *ᵥ z) := by
    -- The previous argument holds at each point.
    have hd := (hf (L z)).hasFDerivAt.comp z L.hasFDerivAt
    rw [he] at hd
    funext i
    have hh := congrArg (fun B : (I → ℝ) →L[ℝ] ℝ => B (Pi.single i 1)) hd.fderiv
    have hv : L (Pi.single i 1) = ∑ j, T j i • (Pi.single j 1 : I → ℝ) := by
      ext j
      simp [L, Matrix.mulVecLin, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]
    have hs (j : I) : T j i = T i j := congrFun (congrFun ht i) j
    simp only [ContinuousLinearMap.comp_apply, hv, map_sum, map_smul, smul_eq_mul] at hh
    change (fderiv ℝ f z) (Pi.single i 1) =
      ∑ j, T j i * (fderiv ℝ f (T *ᵥ z)) (Pi.single j 1) at hh
    simpa [grad, coordDeriv, Matrix.mulVec, dotProduct, hs] using hh
  have ha := hgrad (T *ᵥ z)
  rw [Matrix.mulVec_mulVec, hi] at ha
  have hb := hgrad z
  rw [← ha] at hb
  exact ⟨hb.symm, by rw [hb]; exact ha.symm⟩

omit [DecidableEq I] in
private theorem angle_project (T : Matrix I I ℝ) (hi : T * T = T)
    (m z ζ : I → ℝ) (θ : ℝ) :
    T *ᵥ gaussianAngle m (T *ᵥ z) ζ θ = T *ᵥ gaussianAngle m z ζ θ := by
  have he (v : I → ℝ) : gaussianAngle m v ζ θ =
      m + Real.cos θ • (v - m) + Real.sin θ • ζ := by
    ext i
    simp [gaussianAngle]
  simp only [he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, hi]

private theorem g0_project_arg (T P : Matrix I I ℝ) (hi : T * T = T)
    (m : I → ℝ) {f : (I → ℝ) → ℝ} (h : ∀ z, f (T *ᵥ z) = f z) (z : I → ℝ) :
    gaussianG0 P m f (T *ᵥ z) = gaussianG0 P m f z := by
  have he (ζ : I → ℝ) (θ : ℝ) :
      f (gaussianAngle m (T *ᵥ z) ζ θ) = f (gaussianAngle m z ζ θ) := by
    rw [← h (gaussianAngle m (T *ᵥ z) ζ θ), angle_project T hi, h]
  funext i
  simp_rw [gaussianG0, he]

private theorem g0_project_value (T P : Matrix I I ℝ) (ht : Tᵀ = T)
    (hi : T * T = T) (hc : Commute T P) (hp : P.PosDef)
    (m : I → ℝ) {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (h : ∀ z, f (T *ᵥ z) = f z) (z : I → ℝ) :
    T *ᵥ gaussianG0 P m f z = gaussianG0 P m f z := by
  let a (θ : ℝ) (j : I) := angleMean P m z (coordDeriv j f) θ
  have hta (θ : ℝ) : T *ᵥ a θ = a θ := by
    ext i
    have hb (j : I) : Integrable (fun ζ => coordDeriv j f
        (gaussianAngle m z ζ θ)) (gaussianCoords 0 P) :=
      jets_integrable (jets_angle_noise (jets_coordDeriv hf j) m z θ) 0 P
    simp only [Matrix.mulVec, dotProduct, a, angleMean]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ => (hb j).const_mul _)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ζ =>
      congrFun (gradient_project T ht hi (hf.1.differentiable (by simp)) h
        (gaussianAngle m z ζ θ)).2 i
  let b (j : I) := ∫ θ in Set.Ioc 0 (Real.pi / 2), Real.sin θ * a θ j
  have hb (j : I) : IntegrableOn (fun θ => Real.sin θ * a θ j)
      (Set.Ioc 0 (Real.pi / 2)) :=
    (Real.continuous_sin.mul (angleMean_continuous P m z
      (jets_coordDeriv hf j))).integrableOn_Ioc
  have htb : T *ᵥ b = b := by
    ext i
    simp only [Matrix.mulVec, dotProduct, b]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ => (hb j).const_mul _)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ => by
      have he := congrFun (hta θ) i
      simp only [Matrix.mulVec, dotProduct] at he
      simp_rw [mul_left_comm (T i _) (Real.sin θ), ← Finset.mul_sum, he]
  have hg0 : gaussianG0 P m f z = P *ᵥ b := by
    ext i
    unfold gaussianG0
    simp_rw [(GaussianAngleDerivative.proof P m z f hp hf i).2 _ |>.2.2]
    simp_rw [Finset.mul_sum]
    change (∫ θ in Set.Ioc 0 (Real.pi / 2), ∑ j, Real.sin θ * (P i j * a θ j)) =
      (P *ᵥ b) i
    simp_rw [mul_left_comm (Real.sin _) (P i _)]
    rw [integral_finsetSum _ (fun j _ => (hb j).const_mul _)]
    simp [Matrix.mulVec, dotProduct, b, integral_const_mul]
  rw [hg0, Matrix.mulVec_mulVec, hc.eq, ← Matrix.mulVec_mulVec, htb]

private theorem step_jets (P : Matrix I I ℝ) (m : I → ℝ)
    {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W) (hf : HasPolynomialJets f) :
    HasPolynomialJets (spinInverseStep P m W f) := by
  have hs := jets_sum Finset.univ fun i _ =>
    jets_mul (jets_coordDeriv hW i) (jets_gaussianG0 P m hf i)
  have he : spinInverseStep P m W f =
      (fun _ => (-1 : ℝ)) * ∑ i, (coordDeriv i W * fun z => gaussianG0 P m f z i) := by
    funext z
    simp [spinInverseStep, Finset.sum_apply]
  rw [he]
  exact jets_mul (jets_const _) hs

/-- A scalar inverse with projected scalar data and commuting covariance has a smooth
tangent value and is constant on the omitted normal directions. -/
theorem inverse_projected (T P : Matrix I I ℝ) (ht : Tᵀ = T)
    (hi : T * T = T) (hc : Commute T P) (hp : P.PosDef)
    (m : I → ℝ) {W f : (I → ℝ) → ℝ} (hW : HasPolynomialJets W)
    (hf : HasPolynomialJets f) (hWp : ∀ z, W (T *ᵥ z) = W z)
    (hfp : ∀ z, f (T *ᵥ z) = f z) (J : ℕ) :
    let w := liftInverseScalar P m W f J
    ContDiff ℝ (⊤ : ENat) w ∧ (∀ z, w (T *ᵥ z) = w z) ∧
      ∀ z, T *ᵥ w z = w z := by
  let F (j : ℕ) := (spinInverseStep P m W)^[j] f
  have hF (j : ℕ) : HasPolynomialJets (F j) ∧ ∀ z, F j (T *ᵥ z) = F j z := by
    induction j with
    | zero => exact ⟨hf, hfp⟩
    | succ j ih =>
      change HasPolynomialJets ((spinInverseStep P m W)^[j+1] f) ∧ _
      have he : F (j+1) = spinInverseStep P m W (F j) :=
        Function.iterate_succ_apply' _ _ _
      change HasPolynomialJets (F (j+1)) ∧ _
      rw [he]
      refine ⟨step_jets P m hW ih.1, fun z => ?_⟩
      unfold spinInverseStep
      have hgrad := (gradient_project T ht hi (hW.1.differentiable (by simp)) hWp z).1
      have hg0 := g0_project_arg T P hi m ih.2 z
      simp_rw [hg0, show ∀ i, coordDeriv i W (T *ᵥ z) = coordDeriv i W z from
        fun i => congrFun hgrad i]
  dsimp only
  refine ⟨contDiff_pi.mpr fun i => ?_, fun z => ?_, fun z => ?_⟩
  · have he : (fun z => liftInverseScalar P m W f J z i) =
        ∑ j ∈ Finset.range (J+1), (fun z => gaussianG0 P m (F j) z i) := by
      funext z
      simp [spinInverse, F, Finset.sum_apply]
    rw [he]
    exact (jets_sum (Finset.range (J+1)) fun j _ =>
      jets_gaussianG0 P m (hF j).1 i).1
  · funext i
    unfold liftInverseScalar spinInverse
    exact Finset.sum_congr rfl fun j _ => congrFun (g0_project_arg T P hi m (hF j).2 z) i
  · have he : liftInverseScalar P m W f J z =
        ∑ j ∈ Finset.range (J+1), gaussianG0 P m (F j) z := by
      ext i
      simp [spinInverse, F, Finset.sum_apply]
    rw [he, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact g0_project_value T P ht hi hc hp m (hF j).1 (hF j).2 z

end
end SigmaModel.LiftPushforward
