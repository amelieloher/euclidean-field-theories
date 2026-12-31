module

public import SigmaModel.Proofs.Spin.Covariance.NearChart

/-! L3693–L3698. All exponential estimates can use their smallest common
rate, and each polynomial envelope can use a larger common constant. -/

public section

namespace SigmaModel.SpinCovarianceProof

open SpinSource

theorem MixedChartData.mono {I J : Type} [Fintype I] [Fintype J]
    {dist : I ⊕ J → I ⊕ J → ℝ} {o : I} {P : Matrix I I ℝ} {u : I → ℝ}
    {w : J → ℝ} {K K' M σ η η' : ℝ} (H : MixedChartData dist o P u w K M σ η)
    (hK : K ≤ K') (hη : η' ≤ η) (_hσ : 0 ≤ σ) :
    MixedChartData dist o P u w K' M σ η' := by
  let B := H.bounds
  refine ⟨⟨B.nonnegSymm,B.self,B.triangle,B.covariance,fun i => (B.diagonal i).trans hK,
    fun i => (finite_row_rate_mono (P i) (fun j => dist (Sum.inl i) (Sum.inl j))
      hη (fun j => (B.nonnegSymm _ _).1)).trans ((B.row i).trans hK),
    B.mean,B.direction,fun i => (B.meanSup i).trans (by gcongr),B.card.trans (by gcongr),
    B.fineDirection.trans (by gcongr),B.coarse.trans (by gcongr),
    B.coarseDirection.trans (by gcongr)⟩,H.posDef,H.outputRoom⟩

/-- Enlarge the coefficient and Taylor budget simultaneously. -/
@[expose] def CovarianceActionData.mono {I J : Type} [Fintype I] [Fintype J]
    {dist : I ⊕ J → I ⊕ J → ℝ} {w : J → ℝ} {g σ η η' K K' : ℝ} {d : ℕ}
    (H : CovarianceActionData dist w g σ η K d)
    (hd : ∀ i j, 0 ≤ dist i j) (hK : K ≤ K') (hη : η' ≤ η) (hσ : 0 ≤ σ) :
    CovarianceActionData dist w g σ η' K' d :=
  ⟨H.potential,H.quadratic,H.quartic,H.measurable,fun z => (H.bound z).trans (by gcongr),
    fun i => (incident_rate_mono H.quadratic dist i hη (hd i)).trans ((H.incident₂ i).trans hK),
    fun i => (incident_rate_mono H.quartic dist i hη (hd i)).trans ((H.incident₄ i).trans hK),
    fun z hz => (H.taylor z hz).trans (by gcongr)⟩

end SigmaModel.SpinCovarianceProof
