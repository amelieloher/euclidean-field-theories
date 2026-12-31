module

public import SigmaModel.Proofs.Pin.ZeroSums.Bracket
public import SigmaModel.Proofs.Pin.ZeroSums.InverseLinear
public import SigmaModel.Proofs.Pin.ZeroSums.ReadJets
public import SigmaModel.Statements.Pin.Auxiliary

/-! The common substitution, vector inverse and pushforward in L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Bg.Homotopy Finset
open scoped Matrix

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)
variable {K : Type} [Fintype K]

private theorem chart_sum_zero (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : K → PinSource ((liftAux L D.strength).Grp 1) n)
    (h : ∀ z x, (∑ k, pinSource D.uncut (D.chart.read V z) V (S k) x) = 0)
    (z : D.InputCoord → ℝ) (j : D.InputCoord) :
    (∑ k, D.pinChartSource V (S k) z j) = 0 := by
  let q := D.chart.read V z
  let F := fun k => pinSource D.uncut q V (S k)
  have hF : (∑ k, F k) = 0 := by
    funext x
    simpa only [Finset.sum_apply, Pi.zero_apply, F, q] using h z x
  have hg : liftGenerator (∑ k, F k) j.1 = 0 := by
    rw [hF]
    unfold liftGenerator
    apply sum_eq_zero
    intro a _
    ext v j
    simp [smul_apply]
  rw [generator_sum] at hg
  let p := V (D.chart.parent j.1)
  let G := fun k => liftGenerator (F k) j.1 (q j.1)
  have hG : (∑ k, G k) = 0 := by
    have h := congrArg (fun M : Amb n →L[ℝ] Amb n => M (q j.1)) hg
    simpa only [_root_.sum_apply, zero_apply, G] using h
  let M : Amb n →L[ℝ] ℝ :=
    (EuclideanSpace.proj j.2).comp ((SpinTangent p).subtypeL.comp (SpinOutput.project p))
  have he : (∑ k, D.pinChartSource V (S k) z j) =
      (spinNoise D.strength)⁻¹ * M (∑ k, G k) := by
    rw [map_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    rfl
  rw [he, hG, map_zero, mul_zero]

omit [Fintype K] in
private theorem vector_inverse_zero {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ) (J : ℕ)
    (z : I → ℝ) (i j : I) :
    liftInverseVector P m W (fun _ _ => 0) J z i j = 0 := by
  have hG (z : I → ℝ) (i j : I) : gaussianG1 P m (fun _ _ => 0) z i j = 0 := by
    simp [gaussianG1, wedgeCoeffs]
  have hT (h : ℕ) : (liftInverseVectorStep P m W)^[h] (fun _ _ => 0) =
      (fun _ _ => 0) := by
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [Function.iterate_succ_apply', ih]
      funext z j
      simp [liftInverseVectorStep, hG]
  simp [liftInverseVector, hT, hG]

/-- A common chart inverse and pushforward preserve zero sums over source labels. -/
theorem uncut_tensor_sum_zero (order : ℕ)
    (q : Config ((liftAux L D.strength).Grp 0) n)
    (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : K → PinSource ((liftAux L D.strength).Grp 1) n)
    (h : ∀ z x, (∑ k, pinSource D.uncut (D.chart.read V z) V (S k) x) = 0)
    (hs : ∀ k j, HasPolynomialJets (fun z => D.pinChartSource V (S k) z j))
    (hP : (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef)
    (hW : HasPolynomialJets (D.chart.perturbation V))
    (x y : LiftLabel ((liftAux L D.strength).Grp 0) n) :
    (∑ k, D.pinUncutTensor order q V (S k) x y) = 0 := by
  classical
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let W := D.chart.perturbation V
  let z := D.chart.coordinates q V
  let F := fun k => D.pinChartSource V (S k)
  have hsum : (fun z j => ∑ k, F k z j) = (fun _ _ => 0) := by
    funext z j
    exact chart_sum_zero D V S h z j
  have hInv (i j : D.InputCoord) :
      (∑ k, D.pinChartInverse order V (S k) z i j) = 0 := by
    change (∑ k, liftInverseVector P m W (F k) order z i j) = 0
    rw [← vector_inverse_sum P m W hP hW F hs, hsum]
    exact vector_inverse_zero P m W order z i j
  let U := Matrix.of fun (a : LiftLabel ((liftAux L D.strength).Grp 0) n) j =>
    let v := fderiv ℝ (fun w => D.chart.openRead V w a.1) z (Pi.single j 1)
    liftPlaneCoord a.2 (spinGenerator (q a.1) v)
  change (∑ k, liftTensor U (D.pinChartInverse order V (S k) z) x y) = 0
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_mul, ← mul_sum, hInv, mul_zero, zero_mul]

end

end SigmaModel.PinZeroSums
