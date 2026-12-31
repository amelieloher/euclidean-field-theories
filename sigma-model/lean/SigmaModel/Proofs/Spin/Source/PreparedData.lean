module

public import SigmaModel.Proofs.Spin.Source.PointPrepared
public import SigmaModel.Proofs.Spin.Source.PointAction
public import SigmaModel.Proofs.Spin.Source.RowGrowth

/-!
# Assembly of realized chart and row budgets
L3477–L3494. The pointwise bounds provide all the hypotheses of
the scalar source estimate on each fixed-pole variation.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus

/-- The quantitative data of a realized point, once the row and potential bounds
have been obtained from the step. -/
theorem prepare_data {L r n l : ℕ} [NeZero L] [NeZero n] {S S' : Finset Lattice}
    (P : PredictionPoint L r n S S') (q : (spinAux L r).Grp 0 → ℝ) (q' : S' → ℝ)
    (hx : P.x.1 = P.o) (hY : P.Y.1 = P.grid.index P.o) (hreg : P.grid.IsLawful)
    (hPQ : ((spinAux L r).per 0).IsCoarse P.grid ((spinAux L r).per 1))
    (hb : 0 < spinNoise P.b') (hJ : 1 ≤ P.J) (hg : 0 < spinNoise P.D.b)
    (hg' : spinNoise P.D.b ≤ 1) (hRatio : spinNoise P.b' / spinNoise P.D.b ≤ 2)
    (hσ : 1 ≤ P.D.σ) (B Babs K η M κ D : ℝ) (hB : 0 ≤ B) (hBa : 0 ≤ Babs)
    (hη : 0 < η) (hD : 0 ≤ D) (_hM : 1 ≤ M) (hK : 2 ≤ K)
    (hrow : ∀ (w : (spinAux L r).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L r).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, P.D.ops.pred (inputLabel P.grid P.o x) y • w y
      ‖v P.o‖ ≤ B ∧ ∀ x, ‖v x - v P.o‖ ≤ B / L * euclNorm (x - P.o) ^ 2)
    (H : P.RowBounds B Babs) (hP : P.covariance.PosSemidef)
    (hcov : ∀ i, ∑ j, Real.exp (η * ((spinAux L r).per 0).dist i.1 j.1) *
      |P.covariance i j| ≤ K)
    (hcard : (Fintype.card (((spinAux L r).Grp 0 × Fin n) ⊕
      ((spinAux L r).Grp 1 × Fin n)) : ℝ) ≤ K * P.D.σ ^ 20)
    (hKg : 1 + Babs * (48 * 4 ^ 12) + (1 + Babs) * (32 * 4 ^ 20) ≤ K)
    (hMg : (1 + 2 * P.J * B + 2 * B / L * P.J + 2 * B + 2 * B / L +
      32 * P.J + 32) * P.outputSize ≤ M)
    (hroom : ‖P.coords‖ ≤ P.D.σ ^ 12)
    (hW : ContDiff ℝ 1 P.potential)
    (hWs : ∀ z, |P.potential (z,P.coords)| ≤ spinNoise P.D.b)
    (hSs : ∀ u, SpinVelocity P.Y P.b' P.V u → ∀ z, |P.score u z| ≤ spinNoise P.D.b)
    (hDh : (1 + Babs) * (32 * 4 ^ 20) ≤ D)
    (A : ℝ) (hA : 0 ≤ A) (hAK : A * (1 + D) ≤ K) (d : ℕ)
    (D₂ : (Fin 2 → ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n)) → ℝ)
    (D₄ : (Fin 4 → ((spinAux L r).Grp 0 × Fin n) ⊕ ((spinAux L r).Grp 1 × Fin n)) → ℝ)
    (h₂ : ∀ i, spinWickIncident (pointJointDist P) η i D₂ ≤ K)
    (h₄ : ∀ i, spinWickIncident (pointJointDist P) η i D₄ ≤ K)
    (he : ∀ z w, ‖z‖ ≤ P.D.σ ^ 18 → ‖w‖ ≤ P.D.σ ^ 12 →
      let err := fun q : Src L r n × FixedPoleOut L r n =>
        P.potential q - spinNoise P.D.b ^ 2 *
          (spinWickEval D₂ (Sum.elim q.1 q.2) + spinWickEval D₄ (Sum.elim q.1 q.2))
      ‖err (z,w)‖ + ‖fderiv ℝ err (z,w)‖ ≤ A * spinNoise P.D.b ^ 4 * P.D.σ ^ d)
    (u : S' → Amb n) (hu : SpinVelocity P.Y P.b' P.V u)
    (Hout : ReadoutChartBounds 0 (fullCoords P.pole (spinNoise P.D.b) (ambientConfig P.V))
      (fullCoords P.pole (spinNoise P.D.b) u) (fun i j => euclNorm (i.1.1 - j.1.1))
      (P.Y, 0) P.D.σ K M)
    (Hrow : SourceRowComparison (l := l) P.pole q q' P.D.ops.cov P.mean (P.translated u)
      (fullCoords P.pole (spinNoise P.D.b) (ambientConfig P.V))
      (fullCoords P.pole (spinNoise P.D.b) u) (spinNoise P.D.b) M K κ) :
    let g := spinNoise P.D.b
    let w := fullCoords P.pole g (ambientConfig P.V)
    let v := fullCoords P.pole g u
    SourceJointBounds (pointJointDist P) (P.inLabel P.x, 0) P.covariance P.mean
      (P.translated u) P.coords (P.dir u) K M P.D.σ η ∧
    ReadoutChartBounds 0 w v (fun i j => euclNorm (i.1.1 - j.1.1)) (P.Y, 0) P.D.σ K M ∧
    SourceRowComparison (l := l) P.pole q q' P.D.ops.cov P.mean (P.translated u) w v g M K κ ∧
    ∃ A' : SourceActionData (pointJointDist P) (P.translated u) P.coords (P.dir u)
      g P.D.σ K η (d + 20),
      A'.W = (fun z => P.potential (z,P.coords)) ∧ A'.s = P.score u := by
  intro g w v
  have Hjoint := point_joint_bounds P hx hY hreg hPQ hb hJ hg hRatio hσ B Babs K η M
    hB hBa hη.le hrow H hP hcov hcard hKg hMg hroom u hu
  have hh : ‖(P.translated u, P.dir u)‖ ≤ D * P.D.σ ^ 20 := by
    rw [Prod.norm_def]
    apply max_le
    · refine (pi_norm_le_iff_of_nonneg (by positivity :
        0 ≤ D * P.D.σ ^ 20)).2 fun i => ?_
      refine ((PiLp.norm_apply_le _ i.2).trans (H.translatedSup u hu i.1)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hDh, hBa]
    · refine (pi_norm_le_iff_of_nonneg (by positivity :
        0 ≤ D * P.D.σ ^ 20)).2 fun i => ?_
      refine ((PiLp.norm_apply_le _ i.2).trans (H.dirSup u hu i.1)).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hDh, hBa]
  exact ⟨Hjoint, Hout, Hrow, point_action_data P u K η A D hK hη hA hD hAK d
    hσ hg.le hg' hW hWs (hSs u hu) hh hroom D₂ D₄ h₂ h₄ he⟩

end SigmaModel.SpinSource
