module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Statements.FormCalc.Subdivision
public import SigmaModel.Proofs.Point.Weighted.Restriction
public import SigmaModel.Proofs.Cost.Adjoint.SlowTest

/-! # PointProjectWeighted (L7575–L7587, L7993–L8012)

Apply exterior weight duality at exponent p/2 to the conditional resolvent. Its
measurable representatives are admissible one-label tests with graph norm at most one. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc Bg PointWeighted CostAdjoint

/-- A bound on weighted admissible one-label tests controls the slow projection norm. -/
theorem PointProjectWeighted.proof_of (hDual : FormCalc.NormDual.Stmt) :
    PointProjectWeighted.Stmt := by
  intro n R _ hn _ β r p K hβ hr hp hK μ Q U hU hU₂ hbound
  have hn' : 0 < n := by omega
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn' β R R
  have hμ := (TorusDisintegration.proof n hn' β R R).2 Q
  have hloc := memLp_boxArr_self_restrict Q hU₂
  have hm : 1 < p / 2 := by linarith
  have hdual := hDual ℝ n 1 R R hn' β r hβ hr Q μ hμ (p / 2) hm U hU hloc
  have hnorm := (hdual.2.2.2 K hK).2
  change slowNorm β r Q p U μ ≤ ENNReal.ofReal K
  rw [show p = 2 * (p / 2) by ring]
  apply hnorm
  intro v hv Φ hΦ hΦnorm
  simp_rw [boxArr_self_restrict] at hΦnorm
  obtain ⟨V, D, hV, hD, _, _, hrep, htest, _⟩ :=
    exists_slow_test (β := β) (r := r) Q hn' Φ hΦ hΦnorm
  have hg (η : Config (Site R R) n) :
      WithLp.toLp 2 (boxCls β Q V η, boxCls β Q D η) ∈
        extGraph ℝ (condLaw β Q η) (fun _ => r / Real.sqrt β) 1 := by
    rw [(hrep η).2.2.1, (hrep η).2.2.2]
    change boxPair β r Q Φ η ∈ _
    exact Submodule.starProjection_apply_mem _ _
  have hb := hbound v hv V D hV hD
    (Filter.Eventually.of_forall fun η => ⟨(hrep η).1, (hrep η).2.1, hg η⟩) htest
  change |∫ η, Real.sqrt (v η) *
    ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ ∂μ| ≤ K
  have he : (∫ η, Real.sqrt (v η) *
      ⟪(boxPair β r Q Φ η).fst, boxCls β Q U η⟫_ℝ ∂μ) =
      costBoxPairing β Q v U V := by
    unfold costBoxPairing
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun η => by simp only [(hrep η).2.2.1]
  rw [he]
  exact hb

end SigmaModel
