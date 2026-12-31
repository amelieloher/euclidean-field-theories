module

public import SigmaModel.Defs.Pin.Local
public import SigmaModel.Proofs.Lift.Pushforward.Precision
public import SigmaModel.Proofs.Spin.Divergence.DensityDivergence

/-! Coordinate score for PinTensorResidual, L4436 and L4489. At a tangent
coordinate the score has no normal part. -/

public section

open scoped Matrix
open ContinuousLinearMap Matrix
namespace SigmaModel.PinTensorResidual

open Bg LiftPushforward
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The gradient of a function that ignores the normal directions is tangent
at a projected point. -/
theorem gradient_projected (T : Matrix I I ℝ) (ht : Tᵀ = T)
    (f : (I → ℝ) → ℝ) (z : I → ℝ) (hz : T *ᵥ z = z)
    (hf : DifferentiableAt ℝ f z) (hfp : ∀ y, f (T *ᵥ y) = f y) :
    T *ᵥ (fun i => coordDeriv i f z) = fun i => coordDeriv i f z := by
  let L := T.mulVecLin.toContinuousLinearMap
  have he : f ∘ L = f := funext hfp
  have hd : HasFDerivAt f (fderiv ℝ f z) (L z) := by
    change HasFDerivAt f (fderiv ℝ f z) (T *ᵥ z)
    rw [hz]
    exact hf.hasFDerivAt
  have hc := hd.comp z L.hasFDerivAt
  rw [he] at hc
  funext i
  have hh := congrArg (fun K : (I → ℝ) →L[ℝ] ℝ => K (Pi.single i 1)) hc.fderiv
  have hv : L (Pi.single i 1) = ∑ j, T j i • (Pi.single j 1 : I → ℝ) := by
    ext j
    simp [L, mulVecLin, mulVec, dotProduct, Pi.single_apply, mul_ite]
  change (fderiv ℝ f z) (Pi.single i 1) = fderiv ℝ f z (L (Pi.single i 1)) at hh
  rw [hv, map_sum] at hh
  simp only [map_smul, smul_eq_mul] at hh
  have hs (j : I) : T j i = T i j := congrFun (congrFun ht i) j
  simpa [coordDeriv, mulVec, dotProduct, hs] using hh.symm

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

/-- The quadratic, linear and perturbation score together lie in the tangent
coordinate range at a tangent point. -/
theorem score_projected (z : Coords X n) (hz : D.tangent V *ᵥ z = z)
    (hW : DifferentiableAt ℝ (D.perturbation V) z) :
    let s := fun i => (D.precision V *ᵥ z) i + D.drift V i +
      coordDeriv i (D.perturbation V) z
    D.tangent V *ᵥ s = s := by
  intro s
  have hgrad := gradient_projected (D.tangent V) (tangent_symm D V)
    (D.perturbation V) z hz hW (perturbation_projected D V)
  change D.tangent V *ᵥ ((D.precision V *ᵥ z) + D.drift V +
    (fun i => coordDeriv i (D.perturbation V) z)) = _
  rw [mulVec_add, mulVec_add, drift_projected D V, hgrad, mulVec_mulVec,
    (precision_commutes D V).eq, ← mulVec_mulVec, hz]
  rfl

/-- The full chart action used in the source divergence has exactly the
quadratic-linear score required by the vector inverse. -/
theorem pinChartAction_score {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (V : Config ((liftAux L D.strength).Grp 1) n) (z : D.InputCoord → ℝ)
    (hH : (D.chart.precision V)ᵀ = D.chart.precision V)
    (hW : DifferentiableAt ℝ (D.chart.perturbation V) z) (i : D.InputCoord) :
    Bg.coordDeriv i (D.pinChartAction V) z =
      (D.chart.precision V *ᵥ z) i + D.chart.drift V i +
        Bg.coordDeriv i (D.chart.perturbation V) z := by
  classical
  let H := D.chart.precision V
  let d := D.chart.drift V
  let Q := fun z : D.InputCoord → ℝ => (z ⬝ᵥ (H *ᵥ z)) / 2
  let A := ∑ a, d a • (ContinuousLinearMap.proj a : (D.InputCoord → ℝ) →L[ℝ] ℝ)
  have hA (y : D.InputCoord → ℝ) : A y = ∑ a, d a * y a := by
    simp [A, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have hQ : Differentiable ℝ Q := by
    have hd : Differentiable ℝ (fun z : D.InputCoord → ℝ => ∑ a, z a * (H *ᵥ z) a) :=
      Differentiable.fun_sum fun a _ => (ContinuousLinearMap.proj a).differentiable.mul
        ((ContinuousLinearMap.proj a).comp H.mulVecLin.toContinuousLinearMap).differentiable
    have he : Q = fun y => (2 : ℝ)⁻¹ * ∑ a, y a * (H *ᵥ y) a := by
      funext y
      unfold Q dotProduct
      ring
    rw [he]
    exact hd.const_mul _
  have hQd : coordDeriv i Q z = (H *ᵥ z) i := by
    have h := Bg.quadratic_coordDeriv H hH 0 z i
    simpa [Q] using h
  have he : D.pinChartAction V = fun y => Q y + A y + D.chart.perturbation V y := by
    funext y
    rw [hA]
    rfl
  have hQA : DifferentiableAt ℝ (fun y => Q y + A y) z :=
    (hQ z).add A.differentiableAt
  rw [he, coordDeriv, fderiv_fun_add hQA hW,
    fderiv_fun_add (hQ z) A.differentiableAt, A.fderiv]
  simp only [_root_.add_apply]
  change coordDeriv i Q z + A (Pi.single i 1) + coordDeriv i (D.chart.perturbation V) z = _
  rw [hQd, hA]
  simp [Pi.single_apply, mul_ite, d, H]

end
end SigmaModel.PinTensorResidual
