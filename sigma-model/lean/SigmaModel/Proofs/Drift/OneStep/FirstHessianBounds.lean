module

public import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
public import SigmaModel.Proofs.Drift.OneStep.FirstHessianDifference
import SigmaModel.Proofs.Drift.OneStep.OrderZero

/-!
# The first Hessian one-step bounds

L2387–L2390 and L2412–L2420. The scalar coefficient equation
and its consecutive comparison give both estimates at index two.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem first_hessian_bounds (hSchur : DriftSchurBounds.Stmt)
    (hReg : DriftMapRegularity.Stmt) (hFold : DriftMapFoldingJets.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
        ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
          (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
          (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
          (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
          IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
          ∀ i,
            let N := fun i k => driftJetPartDistance h (T i) ⟨0,0,0⟩ k
            let δ := fun i k => driftJetPartDistance h (T (i+1)) (T i) k
            (∀ k < (2 : Fin 6), N i k ≤ ENNReal.ofReal U ∧ N (i+1) k ≤ ENNReal.ofReal U) →
            N (i+1) 2 ≤ ENNReal.ofReal (1/4)*N i 2+ENNReal.ofReal C ∧
              (N i 2 ≤ ENNReal.ofReal U →
                δ (i+1) 2 ≤ ENNReal.ofReal (1/4)*δ i 2+
                  ENNReal.ofReal C*∑ k ∈ Finset.univ.filter (· < (2:Fin 6)),δ i k) := by
  obtain ⟨h₁,hh₁,data⟩ := first_hessian_data hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₂,hh₂,diff⟩ := first_hessian_difference hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₃,hh₃,lead⟩ := leading_hessian_bounds hSchur φ hφ F
  refine ⟨min h₁ (min h₂ h₃),lt_min hh₁ (lt_min hh₂ hh₃),fun h hh hr => ?_⟩
  obtain ⟨L₁,data⟩ := data h hh (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₂,diff⟩ := diff h hh (hr'.trans (min_le_left _ _))
  obtain ⟨L₃,lead⟩ := lead h hh (hr'.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ L₃),fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ L₃)).trans hL
  let U' := max U F.upper
  have hU' : 0 < U' := hU.trans_le (le_max_left _ _)
  have hUU : ENNReal.ofReal U ≤ ENNReal.ofReal U' :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨A,hA,data⟩ := data L ((le_max_left _ _).trans hL) hDy U' hU'
  obtain ⟨B,hB,diff⟩ := diff L ((le_max_left _ _).trans hL') hDy U' hU'
  let C := max A B
  refine ⟨C,hA.trans_le (le_max_left _ _),?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i N δ hPrev
  have hrow := trajectory_leading_row hTraj
  let r := fun x y : Lattice => euclNorm (y-x)
  have hK : driftStripNorm (κ (i+1)) h ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,hrow] using (hPrev 0 (by decide)).2.trans hUU
  have hK' : driftStripNorm (κ (i+2)) h ≤ ENNReal.ofReal U' := by
    have h := (lead L ((le_max_right _ _).trans hL') κ C₀ a T M α ζ
      hForm hFree hTraj hLoc (i+1)).1
    refine (show _ ≤ ENNReal.ofReal F.upper by
      simpa [driftJetPartDistance,hrow] using h).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hF : driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,r] using (hPrev 1 (by decide)).1.trans hUU
  have hF' : driftTensorNorm r h ((T (i+1)).F 0) ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,r] using (hPrev 1 (by decide)).2.trans hUU
  obtain ⟨D,_,_,_,_,_,_,_,_,_,_,hUpper⟩ := data κ C₀ a T M α ζ hForm hFree hTraj hLoc i hK hF
  constructor
  · simpa [N,driftJetPartDistance,C] using hUpper.trans (add_le_add le_rfl
      (ENNReal.ofReal_le_ofReal (le_max_left _ _ : A ≤ C)))
  · intro hN
    have hDiff := diff κ C₀ a T M α ζ hForm hFree hTraj hLoc i hK hK' hF hF'
      (by simpa [N,driftJetPartDistance] using hN.trans hUU)
    have hδ₀ : δ i 0 = driftStripNorm (κ (i+1)-κ i) h := by simp [δ,driftJetPartDistance,hrow]
    have hδ₁ : δ i 1 = driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0) := by
      simp [δ,driftJetPartDistance,r]
    have hfilter : Finset.univ.filter (· < (2:Fin 6)) = {0,1} := by decide
    rw [← hδ₀,← hδ₁] at hDiff
    have h := hDiff.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right _ _ : B ≤ C)) zero_le))
    simpa [hfilter,δ,driftJetPartDistance,hrow,r,C] using h

end SigmaModel.DriftMapOneStepBounds
