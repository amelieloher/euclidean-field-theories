module

public import SigmaModel.Proofs.Pin.TensorResidual.ResidualGeometry
public import SigmaModel.Proofs.Lift.InverseVectorError.Proof
public import SigmaModel.Proofs.Lift.Gaussian.Covariance

/-! Quantitative use of the vector inverse for PinTensorResidual,
L4458–L4461 and L4489–L4493. The order threshold is fixed from the structural
coordinate budgets before the strength threshold is chosen. -/

public section

open scoped Matrix
namespace SigmaModel.PinTensorResidual

open Bg LiftPushforward
noncomputable section

/-- With the inverse data and a nearly output-constant chart divergence, the
finite vector inverse gives the required physical residual at the same accuracy
and with one additional noise factor. -/
theorem inverse_application (n L : ℕ) [NeZero L]
    (c C B : ℝ) (Dpow dpow Apow apow : ℕ) (u v M : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hB : 0 < B)
    (hu : 45 < u) (huv : u < v) (hM : 0 < M) :
    ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
    ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.upper = C →
    ∀ (V : Config ((liftAux L D.strength).Grp 1) n)
      (S : PinSource ((liftAux L D.strength).Grp 1) n)
      (_scaleReady : ChartScale D.chart),
    LiftInverseData c C B D.strength Dpow dpow (D.chart.precision V)
      (D.chart.drift V) (D.chart.perturbation V) →
    (∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i)) →
    (∀ i r, r ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ r (fun y => D.pinChartSource V S y i) z‖ ≤
      B * D.strength ^ Apow * (1 + ‖z‖) ^ apow) →
    ∀ c₀ : ℝ, |c₀| ≤ B * D.strength ^ Apow →
    (∀ z, ‖z‖ ≤ Real.log D.strength ^ v →
      |Bg.coordDiv (fun y j => Bg.coordDeriv j (D.pinChartAction V) y)
        (D.pinChartSource V S) z - c₀| ≤ D.strength ^ (-M - 1)) →
    ∀ (U : ((liftAux L D.strength).Grp 0 → Amb n) → ℝ), Differentiable ℝ U →
      (∀ q, U (ambientConfig q) = D.chart.action q + D.chart.cost q V) →
    ∀ (z : D.InputCoord → ℝ), ‖z‖ ≤ Real.log D.strength ^ u →
      (∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < scale D.chart ^ 60) →
      D.chart.tangent V *ᵥ z = z →
      let q := D.chart.read V z
      ∀ x, ‖liftGenerator (pinSource D.uncut q V S -
          pinDiv (fun r => D.chart.action r + D.chart.cost r V)
            (fun r => D.pinUncutTensor J r V S) q) x (q x)‖ ≤
        K * spinNoise D.strength * D.strength ^ (-M) := by
  classical
  obtain ⟨J₀, hJ₀⟩ := LiftInverseVectorError.proof c C B Dpow dpow Apow apow u v M
    hc hcC hB hu huv hM
  refine ⟨J₀, fun J hJ => ?_⟩
  obtain ⟨K, b₀, hK, hb₀, hInv⟩ := hJ₀ J hJ
  refine ⟨3 * (n+1) * K, b₀, by positivity, hb₀, ?_⟩
  intro D hb hupper V S scaleReady hdata hF hFbound c₀ hc₀ hdiv U hU htrace z hz hplateau hTz q x
  have hW := hdata.2.2.2.1
  have hH : (D.chart.precision V)ᵀ = D.chart.precision V := by
    have hh := hdata.1.1
    ext i j
    have he := congrArg (fun H : Matrix D.InputCoord D.InputCoord ℝ => H i j) hh
    simpa [Matrix.conjTranspose_apply] using he
  have hP := (LiftGaussian.proof c C hc hcC (D.chart.precision V)
    (Real.log D.strength) hdata.1).1
  rw [← hupper] at hP
  let score := fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
    coordDeriv i (D.chart.perturbation V) y
  have hscore y : (fun i => coordDeriv i (D.pinChartAction V) y) = score y := by
    funext i
    exact pinChartAction_score D V y hH (hW.1.differentiable (by simp) y) i
  have hnear (y : D.InputCoord → ℝ) (hy : ‖y‖ ≤ Real.log D.strength ^ v) :
      |coordDiv score (D.pinChartSource V S) y - c₀| ≤
      D.strength ^ (-M - 1) := by
    rw [← show (fun y => fun i => coordDeriv i (D.pinChartAction V) y) = score
      from funext hscore]
    exact hdiv y hy
  have herr := hInv D.strength (D.chart.precision V) (D.chart.drift V)
    (D.chart.perturbation V) (D.pinChartSource V S) c₀ hb hdata hF hFbound hc₀ hnear z hz
  have herr' : ∀ i, |D.pinChartSource V S z i -
      coordDivTwo score (fun y i j => D.pinChartInverse J V S y i j) z i| ≤
        K * D.strength ^ (-M) := by
    intro i
    simpa [LiftStepData.pinChartInverse, hupper, score] using herr i
  have hε : 0 ≤ K * D.strength ^ (-M) := by
    exact mul_nonneg hK.le (Real.rpow_nonneg ((Real.exp_pos 1).trans_le (hb₀.le.trans hb)).le _)
  have hp := pin_inverse_residual_bound D V S J scaleReady z hplateau hTz hH hW hF hP U hU
    htrace _ hε herr' x
  refine hp.trans ?_
  have hg := scaleReady.noise_pos.le
  change 0 ≤ spinNoise D.strength at hg
  have he : 0 ≤ D.strength ^ (-M) := Real.rpow_nonneg
    ((Real.exp_pos 1).trans_le (hb₀.le.trans hb)).le _
  nlinarith [mul_nonneg hK.le (mul_nonneg hg he)]

end
end SigmaModel.PinTensorResidual
