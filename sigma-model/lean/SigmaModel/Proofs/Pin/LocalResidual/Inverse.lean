module

public import SigmaModel.Proofs.Pin.LocalResidual.RawData
public import SigmaModel.Proofs.Pin.LocalResidual.VectorGrowth
public import SigmaModel.Statements.Pin.Auxiliary

/-! Coefficient jets for the finite vector inverse, L4463–L4472 and L4563. -/

public section

open scoped Matrix
namespace SigmaModel.PinLocalResidual

open Bg LiftUncutSmoothProof LiftInverseSource

noncomputable section

theorem chartInverse_jets (hSource : PinSourceModerate.Stmt)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) (hpoly : 0 < Bpoly)
    (hc : 0 < c) (hcC : c ≤ C) (J J' : ℕ) (Cjet : ℕ → ℝ) :
    ∃ K b₀ : ℝ, ∃ E : ℕ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ChartReady D →
      D.order = J → D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n) V, D.chart.IsCoherent e V → ∀ S i j z,
        LiftFlatScore.JetAt 1 (fun y => D.pinChartInverse J' V S y i j) z
          (K * D.strength ^ E) := by
  obtain ⟨Ew, hsource⟩ := hSource n L hn hL φ A F σpoly Bpoly d c C hσ hpoly hc hcC 1
  obtain ⟨Ks, bs, hKs, hbs, hsource⟩ := hsource J Cjet
  obtain ⟨Kw, Aw, hKw, hscore⟩ := raw_score_bounds n L hn φ A F σpoly Bpoly d Cjet
  obtain ⟨Km, M, hKm, hmean⟩ := raw_mean_bounds n L hn φ A F c C hc hcC
  let H := 1 + Ks + Kw + Km + 4*(L:ℝ)^2*n
  have hH : 1 ≤ H := by dsimp [H]; linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hHs : Ks ≤ H := by dsimp [H]; linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hHw : Kw ≤ H := by dsimp [H]; linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hHm : Km ≤ H := by dsimp [H]; linarith [show 0 ≤ 4*(L:ℝ)^2*n by positivity]
  have hHcard : 4*(L:ℝ)^2*n ≤ H := by dsimp [H]; linarith
  obtain ⟨K,E,hK,hjet⟩ := Tools.liftInverseVector_growth H c⁻¹ 80 M 1 0 Aw Ew J'
    hH (inv_nonneg.mpr hc.le)
  refine ⟨K, bs, E, hK, hbs, ?_⟩
  intro D hb hr hJ hl hupper hspec e V hcoh S i j z
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  have hPspec : MatrixInSpectralInterval C⁻¹ c⁻¹ P := by
    dsimp [P]
    rw [hupper]
    exact covariance_spectrum hc hcC _ (hspec V) _
  have hP : P.PosSemidef := (raw_cov_posDef D c C hc hcC hupper hspec V).posSemidef
  have hdiag (i : D.InputCoord) : P i i ≤ c⁻¹ := by
    have h := (hPspec.2 (Pi.single i 1)).2
    classical
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, ite_mul, mul_ite] using h
  have hbpos := hr.positive
  have hspos : 0 ≤ Real.log D.strength := zero_le_one.trans hr.hs
  have hlog : Real.log D.strength ≤ D.strength := by
    linarith [Real.log_le_sub_one_of_pos hr.positive]
  have hcard : (Fintype.card D.InputCoord : ℝ) ≤ H * D.strength ^ 80 :=
    (LiftChartBounds.aux_card_le n L hr.hs).trans (by
      gcongr)
  have hm : ‖m‖ ≤ H * D.strength ^ M :=
    (hmean D hr hl.2.1 hl.1 hl.2.2.1 hupper hspec e V hcoh).trans
      (mul_le_mul hHm (pow_le_pow_left₀ hspos hlog M) (by positivity) (by linarith))
  have hw (i : D.InputCoord) z : LiftFlatScore.JetAt 1
      (coordDeriv i (D.chart.perturbation V)) z (H*D.strength^Aw) :=
    (hscore D hr hl e V hcoh z i).mono (by gcongr)
  have hf (j : D.InputCoord) z : LiftFlatScore.JetAt 1
      (fun y => D.pinChartSource V S y j) z (H * D.strength ^ Ew * (1 + ‖z‖)^0) := by
    obtain ⟨hsm, h⟩ := hsource D hb hJ hupper hl hspec e V hcoh S j
    have hj := Tools.jetAt_of_liftJetLe_at h (Set.mem_univ z)
      (hsm.contDiffAt.of_le (by simp))
    refine hj.mono ?_
    simp only [pow_zero, mul_one]
    gcongr
  have hh := hjet D.strength P m (D.chart.perturbation V) (D.pinChartSource V S)
    hr.hb hP hdiag hcard hm hw hf i j z
  simpa only [pow_zero, mul_one, LiftStepData.pinChartInverse, Matrix.of_apply, P, m] using hh

end
end SigmaModel.PinLocalResidual
