module

public import SigmaModel.Proofs.Pin.Inputs.VerticalMoment
public import SigmaModel.Proofs.Pin.LocalResidual.Proof
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
public import SigmaModel.Proofs.Loc.FreeMoment.Kernels

/-! Uniform data for the exceptional part of the vertical cutoff (L4621). -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory Bg PinLocalResidual LiftErrorApproxProof
open scoped Matrix ENNReal

variable {n L J : ℕ} [NeZero L] {X : TorusChain} {R : PinRun n L}

@[expose] noncomputable def residualConstant (n : ℕ) (M : ℝ) :=
  (Fintype.card (RotPlane n):ℝ) *
    ((Fintype.card (RotPlane n):ℝ)*(1+2*n) +
      4*(Fintype.card (RotPlane n):ℝ) + 4*(Fintype.card (RotPlane n):ℝ)^2+4)*M^3

/-- Fixed-step data for the bad event, with the tail already paying for the source count. -/
structure VerticalControl (R : PinRun n L) (X : TorusChain) (i : Fin J) (p ε : ℝ) where
  M : ℝ
  B : ℝ
  E : ℝ
  large : 1 ≤ M
  gap_nonneg : 0 ≤ E
  step : StepControl (R.lift i) X i R.order R.grid R.strength R.beta M B
  coarse : (X.per i).IsCoarse (R.lift i).grid (X.per (i.val+1))
  log_large : 2 ≤ Real.log (R.lift i).strength
  gap : ∀ x, eLpNorm (cutoffGap R i x) (ENNReal.ofReal (2*p)) (R.law X J) ≤ ENNReal.ofReal E
  budget : ∀ x, (residualConstant n M*(sourceSupport (R.lift i) X i x).card +
    (∑ Y, |prediction i R X x Y|)*Fintype.card (RotPlane n))*E ≤ ε

theorem vertical_control_bound {k : Fin (J+1)}
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (H : SmoothData (X := X) R k) {S : Set (X.Grp k)} (hA : PinStart X k S A)
    (i : Fin J) (hi : i.val < k.val) (p ε V : ℝ) (hp : 1 ≤ p) (hV : 0 ≤ V)
    [IsFiniteMeasure (R.law X J)] (h : VerticalControl R X i p ε)
    (hw : pinSup (R.law X J) (2*p) (fun S q =>
      sourceWeight (R.atLevel X k A (i.val+1) q).1 (R.atLevel X k A (i.val+1) q).2 S) ≤
      ENNReal.ofReal V) (x : X.Grp i) :
    eLpNorm (fun q => liftAtSite (pinVertical (q i.castSucc) (R.stepError X k A i q)) x)
      (ENNReal.ofReal p) (R.law X J) ≤ ENNReal.ofReal (ε*V) := by
  refine (vertical_error_bound A H hA i hi p h.E V h.M h.B hp h.gap_nonneg hV h.large
    x h.step h.coarse h.log_large (h.gap x) hw).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.budget x) hV

theorem truncated_row (A : ℕ → ℝ) (F : FormClass) (L : ℕ) :
    ∃ P : ℝ, 0 < P ∧ ∀ (n : ℕ) [NeZero L] (D : LiftStepData n L)
      (X : TorusChain) (i : ℕ), D.grid.IsRegular A → D.grid.side = L →
      IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      ∀ x, (∑ Y, |foldKernel (X.per i).lift (X.per (i+1)).proj
        (liftTruncatedPred D.grid D.covariance (Real.log D.strength)) x Y|) ≤ P := by
  obtain ⟨a,B,ha,hB,hP⟩ := LiftSource.fixed_side_prediction A F L
  refine ⟨(1+Real.exp (a*L))*B,by positivity,?_⟩
  intro n _ D X i hg hside hf hc x
  obtain ⟨⟨hs,hsum⟩,_⟩ := LiftSource.compensated_prediction_row hg hf hc ha.le
    (hP hg hside hf hc) (Real.log D.strength) ((X.per i).lift x)
  have hweight Y : ‖liftTruncatedPred D.grid D.covariance (Real.log D.strength)
      ((X.per i).lift x) Y‖ ≤ Real.exp (a*D.grid.centreDist ((X.per i).lift x) Y) *
        ‖liftTruncatedPred D.grid D.covariance (Real.log D.strength) ((X.per i).lift x) Y‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  have hsum' := hs.of_nonneg_of_le (fun Y => norm_nonneg _) hweight
  have hbound := (hsum'.tsum_le_tsum hweight hs).trans hsum
  rw [hside] at hbound
  simpa only [Real.norm_eq_abs] using LocFreeMoment.fold_row_bound
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength))
    (X.per i).lift (X.per (i+1)).proj x hsum' hbound

end SigmaModel.PinInputs
