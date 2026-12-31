module

public import SigmaModel.Proofs.Drift.OneStep.FirstQuarticRaw
public import SigmaModel.Proofs.Drift.OneStep.AlphaBounds
public import SigmaModel.Proofs.Drift.OneStep.TensorNormalization
import SigmaModel.Proofs.Drift.OneStep.OrderZero

/-!
# First quartic one-step bounds after normalization

L2400–L2402, L2412–L2420. The scalar normalization term is
bounded in the preceding input components and the leading
quartic difference. The sharp diagonal is retained.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem first_quartic_bounds (hSchur : DriftSchurBounds.Stmt)
    (hReg : DriftMapRegularity.Stmt) (hHigh : DriftHighPrediction.Stmt)
    (hFold : DriftMapFoldingJets.Stmt)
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
            (∀ k < (4 : Fin 6), N i k ≤ ENNReal.ofReal U ∧ N (i+1) k ≤ ENNReal.ofReal U) →
            N (i+1) 4 ≤ ENNReal.ofReal (1/4)*N i 4+ENNReal.ofReal C ∧
              (N i 4 ≤ ENNReal.ofReal U →
                δ (i+1) 4 ≤ ENNReal.ofReal (1/4)*δ i 4+
                  ENNReal.ofReal C*∑ k ∈ Finset.univ.filter (· < (4:Fin 6)),δ i k) := by
  obtain ⟨h₁,hh₁,raw⟩ := first_quartic_raw_bounds hReg hHigh hFold d hd φ hφ F
  obtain ⟨h₂,hh₂,alph⟩ := alpha_bounds hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₃,hh₃,leadF⟩ := leading_quartic_difference hReg hHigh d hd φ hφ F
  obtain ⟨h₄,hh₄,leadK⟩ := leading_hessian_bounds hSchur φ hφ F
  refine ⟨min h₁ (min h₂ (min h₃ h₄)),lt_min hh₁ (lt_min hh₂ (lt_min hh₃ hh₄)),
    fun h hh hr => ?_⟩
  obtain ⟨L₁,raw⟩ := raw h hh (hr.trans (min_le_left _ _))
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₂,alph⟩ := alph h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₃,leadF⟩ := leadF h hh (hr''.trans (min_le_left _ _))
  obtain ⟨L₄,leadK⟩ := leadK h hh (hr''.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ (max L₃ L₄)),fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ (max L₃ L₄))).trans hL
  have hL'' := (le_max_right L₂ (max L₃ L₄)).trans hL'
  let U' := max U F.upper
  have hU' : 0 < U' := hU.trans_le (le_max_left _ _)
  have hUU : ENNReal.ofReal U ≤ ENNReal.ofReal U' :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  obtain ⟨A,hA,raw⟩ := raw L ((le_max_left _ _).trans hL) hDy U' hU'
  obtain ⟨B,hB,alph⟩ := alph L ((le_max_left _ _).trans hL') hDy U' hU'
  obtain ⟨D,hD,leadF⟩ := leadF L ((le_max_left _ _).trans hL'') U' hU'
  let C := A+B*U'+B*(1+D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i N δ hPrev
  let r := fun x y : Lattice => euclNorm (y-x)
  let W (j : ℕ) := (T (j+1)).F 1+α j • (T (j+1)).F 0
  have hrow := trajectory_leading_row hTraj
  have hPrev' (k : Fin 6) (hk : k < 4) :
      N i k ≤ ENNReal.ofReal U' ∧ N (i+1) k ≤ ENNReal.ofReal U' :=
    ⟨(hPrev k hk).1.trans hUU,(hPrev k hk).2.trans hUU⟩
  have hRaw := raw κ C₀ a T M α ζ hForm hFree hTraj hLoc i hPrev'
  have hF₀ : driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,r] using (hPrev' 1 (by decide)).1
  have hF₀' : driftTensorNorm r h ((T (i+1)).F 0) ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,r] using (hPrev' 1 (by decide)).2
  have hK₀' : driftStripNorm (κ (i+1)) h ≤ ENNReal.ofReal U' := by
    simpa [N,driftJetPartDistance,hrow] using (hPrev' 0 (by decide)).2
  have hK₀'' : driftStripNorm (κ (i+2)) h ≤ ENNReal.ofReal U' := by
    have h := (leadK L ((le_max_right _ _).trans hL'') κ C₀ a T M α ζ
      hForm hFree hTraj hLoc (i+1)).1
    refine (show _ ≤ ENNReal.ofReal F.upper by
      simpa [driftJetPartDistance,hrow] using h).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hAlpha := alph κ C₀ a T M α ζ hForm hFree hTraj hLoc i hK₀' hF₀
  have hAlpha' := (alph κ C₀ a T M α ζ hForm hFree hTraj hLoc (i+1) hK₀'' hF₀').1
  constructor
  · have hNout : N (i+1) 4 = driftTensorNorm r h ((T (i+1)).F 1) := by
      simp [N,driftJetPartDistance,r]
    rw [hNout]
    rw [show (T (i+1)).F 1 = W i-α i • (T (i+1)).F 0 by dsimp [W]; abel]
    refine (tensorNorm_sub_le _ _ _ _).trans ((add_le_add hRaw.1
      ((tensorNorm_smul_le _ _ _ _).trans (mul_le_mul
        (ENNReal.ofReal_le_ofReal hAlpha.1) hF₀' zero_le zero_le))).trans ?_)
    rw [add_assoc,← ENNReal.ofReal_mul hB.le,← ENNReal.ofReal_add hA.le (by positivity)]
    exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (le_add_of_nonneg_right (show 0 ≤ B*(1+D) by positivity)))
  · intro hN
    let Δ := ∑ k ∈ Finset.univ.filter (· < (4:Fin 6)),δ i k
    have hΔ : δ i 0+δ i 1 ≤ Δ := by
      have hsub : ({0,1}:Finset (Fin 6)) ⊆ Finset.univ.filter (· < (4:Fin 6)) := by decide
      exact (by simp : δ i 0+δ i 1 ≤ ∑ k ∈ ({0,1}:Finset (Fin 6)),δ i k).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le))
    have hδ₀ : δ i 0 = driftStripNorm (κ (i+1)-κ i) h := by simp [δ,driftJetPartDistance,hrow]
    have hδ₁ : δ i 1 = driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0) := by
      simp [δ,driftJetPartDistance,r]
    have hf := leadF κ C₀ a T M α ζ hForm hFree hTraj hLoc i hF₀
    have hf' : driftTensorNorm r h ((T (i+2)).F 0-(T (i+1)).F 0) ≤
        ENNReal.ofReal (1+D)*Δ := by
      rw [← hδ₀,← hδ₁] at hf
      refine hf.trans ?_
      rw [ENNReal.ofReal_add zero_le_one hD.le,ENNReal.ofReal_one,add_mul,one_mul]
      exact add_le_add
        ((mul_le_of_le_one_left zero_le (by norm_num)).trans
          ((le_add_of_nonneg_left zero_le).trans hΔ))
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le).trans hΔ) zero_le)
    have ha := hAlpha.2 hK₀'' hF₀'
    rw [← hδ₀,← hδ₁] at ha
    have hNorm := normalized_tensor_diff r h ((T (i+1)).F 0) ((T (i+2)).F 0) (α i) (α (i+1))
    have hNorm' : driftTensorNorm r h (α (i+1) • (T (i+2)).F 0-α i • (T (i+1)).F 0) ≤
        ENNReal.ofReal (B*U'+B*(1+D))*Δ := by
      refine hNorm.trans ((add_le_add
        (mul_le_mul (ha.trans (mul_le_mul_of_nonneg_left hΔ zero_le)) hF₀' zero_le zero_le)
        (mul_le_mul (ENNReal.ofReal_le_ofReal hAlpha') hf' zero_le zero_le)).trans_eq ?_)
      rw [mul_right_comm,← ENNReal.ofReal_mul hB.le,← mul_assoc,← ENNReal.ofReal_mul hB.le,
        ← add_mul,← ENNReal.ofReal_add (by positivity) (by positivity)]
    change driftTensorNorm r h ((T (i+2)).F 1-(T (i+1)).F 1) ≤ _
    rw [show (T (i+2)).F 1-(T (i+1)).F 1 = W (i+1)-W i-
        (α (i+1) • (T (i+2)).F 0-α i • (T (i+1)).F 0) by dsimp [W]; abel]
    refine (tensorNorm_sub_le _ _ _ _).trans ((add_le_add (hRaw.2 (hN.trans hUU)) hNorm').trans ?_)
    rw [add_assoc,← add_mul,← ENNReal.ofReal_add hA.le (by positivity)]
    simp only [C,add_assoc,δ]
    exact le_rfl

end SigmaModel.DriftMapOneStepBounds
