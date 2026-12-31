module

public import SigmaModel.Proofs.Lift.UncutEquivariance.Action
public import SigmaModel.Proofs.Lift.UncutEquivariance.Push
public import SigmaModel.Proofs.Lift.UncutEquivariance.InverseLinear
public import SigmaModel.Proofs.Lift.UncutEquivariance.Jets

/-! Centering and pushing forward the joint score (L4005–L4014). -/

public section

open scoped Matrix
namespace SigmaModel.LiftUncut

open Bg Matrix

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

noncomputable section

abbrev Coord := LiftChart.Coord (Fine D) n

@[expose] def pred : Fine D → Coarse D → ℝ :=
  foldKernel ((liftAux L D.strength).per 0).lift ((liftAux L D.strength).per 1).proj
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength))

@[expose] def source (V : Config (Coarse D) n) (B : LiftLabel (Coarse D) n → ℝ)
    (z : Coord D → ℝ) : ℝ :=
  let S := fun q V => D.chart.action q + D.chart.cost q V
  liftJointDiv S D.chartPrediction B (D.chart.read V z) V -
    liftJointDiv S D.chartPrediction B (D.chart.read V 0) V

abbrev cov (V : Config (Coarse D) n) :=
  liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)

abbrev mean (V : Config (Coarse D) n) := liftGaussianMean (cov D V) (D.chart.drift V)

@[expose] def velocity (V : Config (Coarse D) n) (B : LiftLabel (Coarse D) n → ℝ)
    (z : Coord D → ℝ) : Coord D → ℝ :=
  liftInverseScalar (cov D V) (mean D V) (D.chart.perturbation V) (source D V B) D.order z

theorem source_sum (V : Config (Coarse D) n) (B : LiftLabel (Coarse D) n → ℝ) :
    source D V B = fun z => ∑ a, B a * source D V (Pi.single a 1) z := by
  funext z
  let S := fun q V => D.chart.action q + D.chart.cost q V
  let U : LiftKernel (Fine D) (Coarse D) n := fun _ _ => liftPlaneKernel (pred D)
  change liftJointDiv S U B (D.chart.read V z) V -
    liftJointDiv S U B (D.chart.read V 0) V =
      ∑ a, B a * (liftJointDiv S U (Pi.single a 1) (D.chart.read V z) V -
        liftJointDiv S U (Pi.single a 1) (D.chart.read V 0) V)
  dsimp only [U]
  rw [jointDiv_sum S (pred D) B (D.chart.read V z) V,
    jointDiv_sum S (pred D) B (D.chart.read V 0) V, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

theorem source_jets (V : Config (Coarse D) n) (B : LiftLabel (Coarse D) n → ℝ)
    (hg : 0 ≤ spinNoise D.strength) (hs : 1 ≤ Real.log D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (f : (Fine D → Amb n) × (Coarse D → Amb n) → ℝ) (hf : ContDiff ℝ (⊤ : ENat) f)
    (htrace : ∀ q V, f (ambientConfig q, ambientConfig V) = D.chart.action q + D.chart.cost q V) :
    HasPolynomialJets (source D V B) := by
  exact Bg.Homotopy.jets_sub (score_jets D.chart V hg hs hsmall f hf htrace (pred D) B)
    (Bg.Homotopy.jets_const _)

@[expose] def push (q : Config (Fine D) n) (V : Config (Coarse D) n) (w : Coord D → ℝ)
    (x : LiftLabel (Fine D) n) : ℝ :=
  chartPush D.chart q V w x

private def pushLinear (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (x : LiftLabel (Fine D) n) : (Coord D → ℝ) →ₗ[ℝ] ℝ where
  toFun w := push D q V w x
  map_add' u v := by
    simp [push, chartPush, horizontalCoords, chartVelocity, liftPlaneCoord, spinMatrix,
      spinGenerator, map_add, map_neg,
      add_smul, smul_add]
    ring
  map_smul' a v := by
    simp [push, chartPush, horizontalCoords, chartVelocity, liftPlaneCoord, spinMatrix,
      spinGenerator, map_smul, map_neg,
      smul_smul, mul_comm]
    ring

theorem correction_apply (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (B : LiftLabel (Coarse D) n → ℝ)
    (hP : (cov D V).PosDef) (hW : HasPolynomialJets (D.chart.perturbation V))
    (hf : ∀ a, HasPolynomialJets (source D V (Pi.single a 1))) :
    D.uncutCorrection q V *ᵥ B = push D q V (velocity D V B (D.chart.coordinates q V)) := by
  classical
  have he := inverse_sum (cov D V) (mean D V) (D.chart.perturbation V) hP hW
    (fun a => source D V (Pi.single a 1)) hf B D.order
  rw [← source_sum D V B] at he
  funext x
  rw [Matrix.mulVec, dotProduct]
  change ∑ a, pushLinear D q V x (velocity D V (Pi.single a 1) (D.chart.coordinates q V)) *
    B a = _
  have hw : velocity D V B (D.chart.coordinates q V) =
      ∑ a, B a • velocity D V (Pi.single a 1) (D.chart.coordinates q V) := by
    funext i
    exact (congrFun (congrFun he (D.chart.coordinates q V)) i).trans (by
      simp [velocity, Finset.sum_apply])
  rw [hw]
  change _ = pushLinear D q V x _
  simp [mul_comm]

theorem push_rotate (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (w : Coord D → ℝ) :
    push D (rotConfig r q) (rotConfig r V) (SpinOutput.gaussianRotation r *ᵥ w) =
      liftConj r (push D q V w) :=
  chartPush_rotate D.chart q V r w

theorem conj_add (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (a b : LiftLabel (Fine D) n → ℝ) :
    liftConj r (a + b) = liftConj r a + liftConj r b := by
  funext x
  simp [liftConj, liftPlaneCoord, spinMatrix, liftGenerator, Pi.add_apply, add_smul,
    Finset.sum_add_distrib, map_add]

end

end SigmaModel.LiftUncut
