module

public import SigmaModel.Proofs.Lift.JointDivergence.ClosedJets
public import SigmaModel.Statements.Lift.Expansion

/-! PinSourceDivergence, L4438–L4457. Subtract the value at zero input from the
one-rotation error. This removes the output-only mean even at the boundary. -/

public section

namespace SigmaModel.PinSourceDivergenceProof

open Set Metric Filter LiftJointDivergenceProof

noncomputable section

/-- On a product of closed balls the difference from the zero-input slice
has at most twice the first-jet budget. -/
theorem zero_input_difference_jet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R T B : ℝ} (hR : 0 < R) (hT : 0 < T)
    (f : E × F → ℝ)
    (hf : LiftJetLe 1 (closedBall 0 R ×ˢ closedBall 0 T) B f) :
    LiftJetLe 1 (closedBall 0 R ×ˢ closedBall 0 T) (2*B)
      (fun p => f p - f (p.1,0)) := by
  let S := closedBall (0 : E) R ×ˢ closedBall (0 : F) T
  let P : E × F →L[ℝ] E × F := (ContinuousLinearMap.fst ℝ E F).prod 0
  have hP (p : E × F) : P p = (p.1,0) := rfl
  have hnorm : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    simpa only [hP, one_mul, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] using
      (norm_fst_le p)
  have hS : IsClosed S := isClosed_closedBall.prod isClosed_closedBall
  have hc : Convex ℝ S := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have hne : (interior S).Nonempty := by
    rw [show S = closedBall (0 : E) R ×ˢ closedBall (0 : F) T from rfl, interior_prod_eq]
    refine ⟨(0,0), ?_, ?_⟩
    · exact interior_mono ball_subset_closedBall (by
        rw [isOpen_ball.interior_eq]
        exact mem_ball_self hR)
    · exact interior_mono ball_subset_closedBall (by
        rw [isOpen_ball.interior_eq]
        exact mem_ball_self hT)
  have hmaps : MapsTo P S S := fun p hp => ⟨hp.1, mem_closedBall_self hT.le⟩
  have hmem : MapsTo P (interior S) (interior S) := by
    intro p hp
    change p ∈ interior (closedBall (0 : E) R ×ˢ closedBall (0 : F) T) at hp
    rw [interior_prod_eq] at hp
    change (p.1, (0 : F)) ∈ interior (closedBall (0 : E) R ×ˢ closedBall (0 : F) T)
    rw [interior_prod_eq]
    exact ⟨hp.1, interior_mono ball_subset_closedBall (by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self hT)⟩
  refine closed_first_jet hS hc hne (hf.1.sub
    (hf.1.comp P.contDiff.contDiffOn hmaps)) fun j hj p hp => ?_
  have hd := (hf.1 p (interior_subset hp)).contDiffAt (mem_interior_iff_mem_nhds.mp hp)
  have hdP := (hf.1 (P p) (interior_subset (hmem hp))).contDiffAt
    (mem_interior_iff_mem_nhds.mp (hmem hp))
  have hb₀ := hf.2 j hj p (interior_subset hp)
  have hb₁ := hf.2 j hj (P p) (interior_subset (hmem hp))
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp only [norm_iteratedFDeriv_zero] at hb₀ hb₁ ⊢
    change ‖f p - f (P p)‖ ≤ 2*B
    exact (norm_sub_le _ _).trans (by linarith)
  · simp only [norm_iteratedFDeriv_one] at hb₀ hb₁ ⊢
    change ‖fderiv ℝ (fun p => f p - (f ∘ P) p) p‖ ≤ 2*B
    rw [fderiv_fun_sub (hd.differentiableAt (by norm_num))
      (hdP.differentiableAt (by norm_num) |>.comp p P.differentiableAt),
      fderiv_comp p (hdP.differentiableAt (by norm_num)) P.differentiableAt, P.fderiv]
    exact (norm_sub_le _ _).trans ((add_le_add hb₀
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hnorm).trans hb₁))).trans (by ring_nf; rfl))

end

end SigmaModel.PinSourceDivergenceProof

