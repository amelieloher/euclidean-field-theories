module

public import SigmaModel.Proofs.Drift.OneStep.OrderZero
public import SigmaModel.Proofs.Drift.OneStep.FirstHessianBounds
public import SigmaModel.Proofs.Drift.OneStep.FirstQuarticBounds
public import SigmaModel.Proofs.Drift.OneStep.SecondHessianBounds

/-!
# DriftMapOneStepBounds

L2375–L2422. The six coefficient estimates have the common
diagonal factor one quarter. Taking the minimum admissible
input rate and the maximum side threshold and constants
combines the six sets of estimates.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem assemble (hSchur : DriftSchurBounds.Stmt) (hReg : DriftMapRegularity.Stmt)
    (hHigh : DriftHighPrediction.Stmt) (hFold : DriftMapFoldingJets.Stmt) :
    DriftMapOneStepBounds.Stmt := by
  intro d hd φ hφ F
  obtain ⟨h₀,hh₀,order₀⟩ := order_zero_bounds hSchur hReg hHigh d hd φ hφ F
  obtain ⟨h₁,hh₁,hess₁⟩ := first_hessian_bounds hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₂,hh₂,quart₁⟩ := first_quartic_bounds hSchur hReg hHigh hFold d hd φ hφ F
  obtain ⟨h₃,hh₃,hess₂⟩ := second_hessian_bounds hSchur hReg hFold d hd φ hφ F
  refine ⟨min h₀ (min h₁ (min h₂ h₃)),lt_min hh₀ (lt_min hh₁ (lt_min hh₂ hh₃)),?_⟩
  intro h hh hr
  obtain ⟨L₀,order₀⟩ := order₀ h hh (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁,hess₁⟩ := hess₁ h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₂,quart₁⟩ := quart₁ h hh (hr''.trans (min_le_left _ _))
  obtain ⟨L₃,hess₂⟩ := hess₂ h hh (hr''.trans (min_le_right _ _))
  refine ⟨max L₀ (max L₁ (max L₂ L₃)),?_⟩
  intro L _ hL hDy U hU
  have hL' := (le_max_right L₀ (max L₁ (max L₂ L₃))).trans hL
  have hL'' := (le_max_right L₁ (max L₂ L₃)).trans hL'
  obtain ⟨C₀,hC₀,order₀⟩ := order₀ L ((le_max_left _ _).trans hL) U hU
  obtain ⟨C₁,hC₁,hess₁⟩ := hess₁ L ((le_max_left _ _).trans hL') hDy U hU
  obtain ⟨C₂,hC₂,quart₁⟩ := quart₁ L ((le_max_left _ _).trans hL'') hDy U hU
  obtain ⟨C₃,hC₃,hess₂⟩ := hess₂ L ((le_max_right _ _).trans hL'') hDy U hU
  let C := max C₀ (max C₁ (max C₂ C₃))
  have hC₀' : C₀ ≤ C := le_max_left _ _
  have hC₁' : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂' : C₂ ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC₃' : C₃ ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC₀.trans_le hC₀',?_⟩
  intro κ cov a T M α ζ hForm hFree hTraj hLoc i j N δ hPrev
  have enlarge (j : Fin 6) (B : ℝ) (hBC : B ≤ C)
      (hb : N (i+1) j ≤ ENNReal.ofReal (1/4)*N i j+ENNReal.ofReal B ∧
        (N i j ≤ ENNReal.ofReal U →
          δ (i+1) j ≤ ENNReal.ofReal (1/4)*δ i j+
            ENNReal.ofReal B*∑ k ∈ Finset.univ.filter (· < j),δ i k)) :
      N (i+1) j ≤ ENNReal.ofReal (1/4)*N i j+ENNReal.ofReal C ∧
        (N i j ≤ ENNReal.ofReal U →
          δ (i+1) j ≤ ENNReal.ofReal (1/4)*δ i j+
            ENNReal.ofReal C*∑ k ∈ Finset.univ.filter (· < j),δ i k) :=
    ⟨hb.1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hBC)),
      fun hn => (hb.2 hn).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hBC) zero_le))⟩
  fin_cases j
  · exact enlarge 0 C₀ hC₀' (order₀ κ cov a T M α ζ hForm hFree hTraj hLoc i 0
      (.inl rfl) hPrev)
  · exact enlarge 1 C₀ hC₀' (order₀ κ cov a T M α ζ hForm hFree hTraj hLoc i 1
      (.inr (.inl rfl)) hPrev)
  · exact enlarge 2 C₁ hC₁' (hess₁ κ cov a T M α ζ hForm hFree hTraj hLoc i hPrev)
  · exact enlarge 3 C₀ hC₀' (order₀ κ cov a T M α ζ hForm hFree hTraj hLoc i 3
      (.inr (.inr rfl)) hPrev)
  · exact enlarge 4 C₂ hC₂' (quart₁ κ cov a T M α ζ hForm hFree hTraj hLoc i hPrev)
  · exact enlarge 5 C₃ hC₃' (hess₂ κ cov a T M α ζ hForm hFree hTraj hLoc i hPrev)

end SigmaModel.DriftMapOneStepBounds
