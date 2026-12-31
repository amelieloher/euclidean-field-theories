module

public import SigmaModel.Proofs.Drift.OneStep.SecondHessianResidual
public import SigmaModel.Proofs.Drift.OneStep.CorrectionDirectionComparison
public import SigmaModel.Proofs.Drift.OneStep.SchurCurvature
public import SigmaModel.Proofs.Drift.OneStep.SquareCorrectionsRate
public import SigmaModel.Proofs.Drift.OneStep.SquareRowBounds
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Uniform lower-order residual for the second Hessian

L2406–L2408 and L2418. The two-insertion curvature, first
correction derivative and second correction have a common
output exponent. Their change uses only the first five
coefficient differences.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep

theorem second_residual_bounds (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
        ∀ (T T' : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
          (hT' : IsDriftJetLocal h T')
          (hAff : driftAffine (T'.K 0 0) = driftAffine (T.K 0 0))
          (hA₁ : driftAffine (T.K 1 0) = 0) (hA₁' : driftAffine (T'.K 1 0) = 0),
          IsForm F (T.K 0 0) → IsForm F (T'.K 0 0) →
          (∀ X ∈ [T,T'], let r := fun x y => euclNorm (y-x)
            driftTensorNorm r h (X.F 0) ≤ ENNReal.ofReal U ∧
            driftTensorNorm r h X.G ≤ ENNReal.ofReal U ∧
            driftStripNorm (X.K 1 0) h ≤ ENNReal.ofReal U ∧
            driftTensorNorm r h (X.F 1) ≤ ENNReal.ofReal U) →
          let V := localized_series_direction T hT 1 hA₁ (T.F 1) (hT.2.1 1)
          let V' := localized_series_direction T' hT' 1 hA₁' (T'.F 1) (hT'.2.1 1)
          let Δ := (leading_displacement hh T T' hT hT' hAff).norm+(V'.sub hh V).norm
          ∀ s x, let r := (squarePeriods s).dist
            |squareSecondResidual (L := L) (by omega : 0 < d) φ s T hT hA₁ x| ≤
              C*Real.exp (-c*r 0 x) ∧
            |squareSecondResidual (L := L) (by omega : 0 < d) φ s T' hT' hA₁' x -
              squareSecondResidual (L := L) (by omega : 0 < d) φ s T hT hA₁ x| ≤
              C*Δ.toReal*Real.exp (-c*r 0 x) := by
  obtain ⟨c₁,h₁,hc₁,hh₁,curv⟩ := square_schur_curvature_bounds φ hφ F
  obtain ⟨c₂,h₂,hc₂,hh₂,corr⟩ := correction_direction_comparison hReg d hd φ hφ F
  obtain ⟨c₃,h₃,hc₃,hh₃,stat⟩ := square_corrections_bounds_at_rate hReg d hd φ hφ F
  let c := min c₁ (min c₂ c₃)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  refine ⟨c,min h₁ (min h₂ h₃),hc,lt_min hh₁ (lt_min hh₂ hh₃),fun h hh hr => ?_⟩
  obtain ⟨L₁,curv⟩ := curv h hh (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₂,corr⟩ := corr h hh (hr'.trans (min_le_left _ _))
  obtain ⟨ε,_,L₃,stat⟩ := stat h hh (hr'.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ L₃),fun L _ hL U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ L₃)).trans hL
  obtain ⟨A,hA,curv⟩ := curv L ((le_max_left _ _).trans hL) U hU
  obtain ⟨B,hB,corr⟩ := corr L ((le_max_left _ _).trans hL') U hU
  obtain ⟨D,hD,stat⟩ := stat L ((le_max_right _ _).trans hL') U hU
  let C := A+B*(2*U+1)+D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T T' hT hT' hAff hA₁ hA₁' hF hF' hBound V V' Δ s x r
  let P := squarePeriods s
  let ρ := fun x y : Lattice => euclNorm (y-x)
  let E := leading_displacement hh T T' hT hT' hAff
  let W := V'.sub hh V
  have hΔ : Δ ≠ ∞ := ENNReal.add_ne_top.mpr ⟨E.norm_finite hh,W.norm_finite hh⟩
  have hEN : E.norm ≤ Δ := le_add_of_nonneg_right zero_le
  have hWN : W.norm ≤ Δ := le_add_of_nonneg_left zero_le
  have hV : V.norm ≤ ENNReal.ofReal (2*U) := by
    change driftStripNorm (T.K 1 0) h + driftTensorNorm ρ h (T.F 1) +
      driftTensorNorm ρ h (0 : DriftTensor d Lattice 6) ≤ _
    simp only [tensorNorm_zero,add_zero]
    rw [show 2*U = U+U by ring,ENNReal.ofReal_add hU.le hU.le]
    exact add_le_add (hBound T (by simp)).2.2.1 (hBound T (by simp)).2.2.2
  have hBase (X) (hX : X ∈ [T,T']) :
      driftTensorNorm ρ h (X.F 0) ≤ ENNReal.ofReal U ∧
      driftTensorNorm ρ h X.G ≤ ENNReal.ofReal U := ⟨(hBound X hX).1,(hBound X hX).2.1⟩
  have hCurv := curv (T.K 0 0) (T'.K 0 0) (T.K 1 0) (T'.K 1 0)
    (leading_isDriftScalar le_rfl hF (scalar_row_conv hT 0) hT)
    (leading_isDriftScalar le_rfl hF' (scalar_row_conv hT' 0) hT')
    (localized_row_data hT 1).1 (localized_row_data hT' 1).1
    (even_of_turn fun x => ((localized_row_data hT 1).2.2 x).1)
    (even_of_turn fun x => ((localized_row_data hT' 1).2.2 x).1)
    (hBound T (by simp)).2.2.1 (hBound T' (by simp)).2.2.1 s x
  have hCorr := corr T T' hT hT' hAff hF hF' hBase V V' s 2 (.inl rfl) 0
  let J := squareCorrectionDerivative (L := L) φ s (T.eval 0) V 2 0
  let J' := squareCorrectionDerivative (L := L) φ s (T'.eval 0) V' 2 0
  have hJ : driftTensorNorm P.dist c J ≤ ENNReal.ofReal (B*(2*U)) := by
    rw [ENNReal.ofReal_mul hB.le]
    exact (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
      (min_le_right c₁ _ |>.trans (min_le_left c₂ c₃)) J).trans
      (hCorr.1.trans (mul_le_mul_of_nonneg_left hV zero_le))
  have hJδ : driftTensorNorm P.dist c (J'-J) ≤
      ENNReal.ofReal (B*(2*U+1)*Δ.toReal) := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ B*(2*U+1)),
      ENNReal.ofReal_toReal hΔ,ENNReal.ofReal_mul hB.le,mul_assoc]
    refine (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
      (min_le_right c₁ _ |>.trans (min_le_left c₂ c₃)) _).trans
      (hCorr.2.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ 2*U) zero_le_one,ENNReal.ofReal_one,add_mul,one_mul]
    refine add_le_add ?_ hWN
    rw [mul_comm]
    exact mul_le_mul hV hEN zero_le zero_le
  have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor h ((T.eval 0).entry m) ∧ IsDriftTensor h ((T'.eval 0).entry m) ∧
      driftTensorNorm ρ h ((T.eval 0).entry m) ≤ ENNReal.ofReal U ∧
      driftTensorNorm ρ h ((T'.eval 0).entry m) ≤ ENNReal.ofReal U := by
    rcases hm with rfl | rfl
    · simp only [eval_zero_coefficients,DriftTensors.entry]
      exact ⟨hT.2.1 0,hT'.2.1 0,(hBase T (by simp)).1,(hBase T' (by simp)).1⟩
    · simp only [eval_zero_coefficients,DriftTensors.entry]
      exact ⟨hT.2.2,hT'.2.2,(hBase T (by simp)).2,(hBase T' (by simp)).2⟩
  have hStat := stat (T.K 0 0) (T'.K 0 0) (T.eval 0) (T'.eval 0)
    (leading_isDriftScalar (by linarith) hF (scalar_row_conv hT 0) hT)
    (leading_isDriftScalar (by linarith) hF' (scalar_row_conv hT' 0) hT')
    (by rw [eval_zero_coefficients]; exact scalar_row_conv hT 0)
    (by rw [eval_zero_coefficients]; exact scalar_row_conv hT' 0)
    (localized_row_data hT 0).1 (localized_row_data hT' 0).1 2 (.inl rfl) hIn s 1
  let H := squareCorrections φ L s (T.eval 0) 2 1
  let H' := squareCorrections φ L s (T'.eval 0) 2 1
  have hH : driftTensorNorm P.dist c H ≤ ENNReal.ofReal D :=
    (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
      (min_le_right c₁ _ |>.trans (min_le_right c₂ c₃)) H).trans hStat.1
  have hHδ : driftTensorNorm P.dist c (H'-H) ≤ ENNReal.ofReal (D*Δ.toReal) := by
    rw [ENNReal.ofReal_mul hD.le,ENNReal.ofReal_toReal hΔ]
    refine (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
      (min_le_right c₁ _ |>.trans (min_le_right c₂ c₃)) _).trans
      (hStat.2.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
    simpa only [eval_zero_coefficients,E,leading_displacement,LocalizedCorrectionDirection.norm]
      using hEN
  let e : Amb d := EuclideanSpace.single ⟨0,by omega⟩ 1
  have he : ‖e‖ ≤ 1 := by simp [e]
  have hJb := square_scalar_entry_decay P.dist hc.le (by positivity) J hJ 0 x e he
  have hJδb := square_scalar_entry_decay P.dist hc.le (by positivity) _ hJδ 0 x e he
  have hHb := square_scalar_entry_decay P.dist hc.le hD.le H hH 0 x e he
  have hHδb := square_scalar_entry_decay P.dist hc.le (by positivity) _ hHδ 0 x e he
  have hExp : Real.exp (-c₁*P.dist 0 x) ≤ Real.exp (-c*P.dist 0 x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (DriftHighPrediction.dist_nonneg P 0 x))
  have hCurvB := hCurv.1.trans (mul_le_mul_of_nonneg_left hExp hA.le)
  have hCurvΔ : (driftStripNorm (T'.K 0 0-T.K 0 0) h).toReal +
      (driftStripNorm (T'.K 1 0-T.K 1 0) h).toReal ≤ Δ.toReal := by
    change _ ≤ (E.norm+W.norm).toReal
    rw [ENNReal.toReal_add (E.norm_finite hh) (W.norm_finite hh)]
    have hE : driftStripNorm (T'.K 0 0-T.K 0 0) h ≤ E.norm :=
      (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
    have hW : driftStripNorm (T'.K 1 0-T.K 1 0) h ≤ W.norm :=
      (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
    exact add_le_add (ENNReal.toReal_mono (E.norm_finite hh) hE)
      (ENNReal.toReal_mono (W.norm_finite hh) hW)
  have hCurvD := hCurv.2.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hCurvΔ hA.le) hExp (Real.exp_nonneg _) (by positivity))
  constructor
  · change |squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2 +
      J ![0,x] (fun _ => e)+H ![0,x] (fun _ => e)| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
    refine (add_le_add (add_le_add hCurvB hJb) hHb).trans ?_
    dsimp [C]
    nlinarith [mul_nonneg hB.le (Real.exp_nonneg (-c*P.dist 0 x))]
  · change |squareSchurDirection φ L s (T'.K 0 0) (T'.K 1 0) 2 x / 2 +
        J' ![0,x] (fun _ => e)+H' ![0,x] (fun _ => e) -
        (squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2 +
        J ![0,x] (fun _ => e)+H ![0,x] (fun _ => e))| ≤ _
    rw [show squareSchurDirection φ L s (T'.K 0 0) (T'.K 1 0) 2 x / 2 +
        J' ![0,x] (fun _ => e)+H' ![0,x] (fun _ => e) -
        (squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2 +
        J ![0,x] (fun _ => e)+H ![0,x] (fun _ => e)) =
        (squareSchurDirection φ L s (T'.K 0 0) (T'.K 1 0) 2 x / 2 -
          squareSchurDirection φ L s (T.K 0 0) (T.K 1 0) 2 x / 2) +
        (J'-J) ![0,x] (fun _ => e)+(H'-H) ![0,x] (fun _ => e) by
      simp only [Pi.sub_apply]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
      (add_le_add (add_le_add hCurvD hJδb) hHδb |>.trans_eq ?_))
    dsimp [C]
    ring

end SigmaModel.DriftMapOneStepBounds

