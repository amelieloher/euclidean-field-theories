module

public import SigmaModel.Proofs.Del.Insertion.Zero
public import SigmaModel.Proofs.Del.Insertion.Step

/-!
# p.del.insert from the statements of its parts
P2:L3949-4066. The first line is `insert_zero`, the second `insert_step`.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open scoped ENNReal

namespace SigmaModel.DelInsertion

theorem const_mono {C C' x y : ℝ} (hC : 0 ≤ C) (h : C ≤ C') (hx : 0 ≤ x) :
    ENNReal.ofReal (C*x*y) ≤ ENNReal.ofReal (C'*x*y) := by
  rw [ENNReal.ofReal_mul (mul_nonneg hC hx),ENNReal.ofReal_mul (mul_nonneg (hC.trans h) hx)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hx)) _

theorem proof_of (hN : HistoryNormalisation.Stmt) (hJ : HistoryJointLaw.Stmt)
    (hO : HistoryObservationKernel.Stmt) (hI : DelInitialRecovery.Stmt)
    (hM : DelMicroscopicInsertion.Stmt) (hPR : DelPairedReverse.Stmt)
    (hIm : DelInsertionImage.Stmt) (hCh : DelChildInsertionPath.Stmt)
    (hE : DelBallPathEnvelope.Stmt) (hB : DelProductBalls.Stmt) (hF : DelChildFaces.Stmt)
    (hC : DelCombinedCost.Stmt) (hG : DelInsertionGeometry.Stmt) (hT : DelLevelTests.Stmt)
    (hS : CompactScheduleLegal.Stmt) (hLG : CompactLawGuards.Stmt)
    (hA : GradAllOmissionGradients.Stmt) : DelInsertion.Stmt := by
  intro L r hr a ha
  have hZero := insert_zero hN hI hG hM hIm hS L r hr a ha
  obtain ⟨uMax,cMax,hu,hc,hStep⟩ :=
    insert_step hN hJ hO hPR hIm hCh hE hB hF hC hG hT hS hLG hA L r hr a ha
  refine ⟨uMax,cMax,hu,hc,fun u c hu1 hu2 hc1 hc2 ψ hψ frame hf => ?_⟩
  refine ⟨min (c/10) (1/10),lt_min (by linarith) (by norm_num),le_rfl,fun η hη hη1 => ?_⟩
  obtain ⟨D₁,hD₁,hZero⟩ := hZero ψ hψ frame hf η hη
  obtain ⟨D₂,hD₂,hStep⟩ := hStep u c hu1 hu2 hc1 hc2 ψ hψ frame hf η hη
    (hη1.trans_le (min_le_right _ _))
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),fun ratio hr1 => ?_⟩
  obtain ⟨s₁,hs₁,hZero⟩ := hZero ratio ((le_max_left _ _).trans hr1)
  obtain ⟨s₂,hs₂,hStep⟩ := hStep ratio ((le_max_right _ _).trans hr1)
  refine ⟨max s₁ s₂,hs₁.trans (le_max_left _ _),fun scale hsc => ?_⟩
  obtain ⟨C₁,H₁,hC₁,hH₁,hZero⟩ := hZero scale ((le_max_left _ _).trans hsc)
  obtain ⟨C₂,H₂,hC₂,hH₂,hStep⟩ := hStep scale ((le_max_right _ _).trans hsc)
  refine ⟨max C₁ C₂,max H₁ H₂,hC₁.trans_le (le_max_left _ _),hH₁.trans (le_max_left _ _),
    fun H hH => ?_⟩
  obtain ⟨β₁,hβ₁,hZero⟩ := hZero H ((le_max_left _ _).trans hH)
  obtain ⟨β₂,hβ₂,hStep⟩ := hStep H ((le_max_right _ _).trans hH)
  refine ⟨max β₁ β₂,hβ₁.trans (le_max_left _ _),?_⟩
  intro β R hβ hR hs D hD hDT K hK f hf1 hf2
  refine ⟨?_,fun i => ?_⟩
  · exact (hZero β R ((le_max_left _ _).trans hβ) hR hs D hD K hK f hf1 hf2).trans
      (const_mono hC₁.le (le_max_left _ _) (Real.exp_pos _).le)
  · exact (hStep β R ((le_max_right _ _).trans hβ) hR hs D hD hDT K hK f hf1 hf2 i).trans
      (add_le_add le_rfl (const_mono hC₂.le (le_max_right _ _) (Real.exp_pos _).le))

end SigmaModel.DelInsertion
