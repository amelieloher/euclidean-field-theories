module

public import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.OneStep.QuarticUpper
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# The first affine normalization coefficient

L2387–L2390 and L2418–L2422. The scalar coefficient α is the
affine moment of the leading first correction, hence its
bound and difference depend on the leading scalar and quartic inputs.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem alpha_bounds (hSchur : DriftSchurBounds.Stmt)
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
            let r := fun x y => euclNorm (y-x)
            driftStripNorm (κ (i+1)) h ≤ ENNReal.ofReal U →
            driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U →
            |α i| ≤ C ∧
              (driftStripNorm (κ (i+2)) h ≤ ENNReal.ofReal U →
                driftTensorNorm r h ((T (i+1)).F 0) ≤ ENNReal.ofReal U →
                ENNReal.ofReal |α (i+1)-α i| ≤ ENNReal.ofReal C *
                  (driftStripNorm (κ (i+1)-κ i) h +
                    driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0))) := by
  obtain ⟨h₁,hh₁,data⟩ := first_hessian_data hSchur hReg hFold d hd φ hφ F
  obtain ⟨c,h₂,hc,hh₂,reg⟩ := plane_correction_bounds hReg d hd φ hφ F
  refine ⟨min (c/4) (min h₁ h₂),lt_min (by positivity) (lt_min hh₁ hh₂),fun h hh hr => ?_⟩
  have hhc : 2*h < c := by linarith [hr.trans (min_le_left _ _)]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁,data⟩ := data h hh (hr'.trans (min_le_left _ _))
  obtain ⟨ε,_,L₂,reg⟩ := reg h hh (hr'.trans (min_le_right _ _))
  refine ⟨max L₁ L₂,fun L _ hL hDy U hU => ?_⟩
  obtain ⟨A,hA,data⟩ := data L ((le_max_left _ _).trans hL) hDy U hU
  obtain ⟨R,hR,reg⟩ := reg L ((le_max_right _ _).trans hL) U hU
  obtain ⟨P,hP,aff⟩ := affine_le_strip hh
  let Q := R*DriftHighPrediction.latticeExpSum (c-2*h)
  have hQ : 0 ≤ Q := mul_nonneg hR.le (tsum_nonneg fun _ => Real.exp_nonneg _)
  let C := P*(A+Q)
  refine ⟨C,by positivity,?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i r hk hf
  obtain ⟨D,_,_,_,_,_,hWs,hWe,hWn,hα,_,_⟩ := data κ C₀ a T M α ζ hForm hFree hTraj hLoc i hk hf
  constructor
  · rw [hα]
    exact (aff hA.le hWs hWe hWn).trans (by dsimp [C]; nlinarith [mul_nonneg hP.le hQ])
  · intro hk' hf'
    obtain ⟨D',_,_,_,_,_,hWs',hWe',hWn',hα',_,_⟩ :=
      data κ C₀ a T M α ζ hForm hFree hTraj hLoc (i+1) hk' hf'
    let A₀ : DriftTensors d Lattice := ⟨(T i).K 0,(T i).F 0,0⟩
    let A₁ : DriftTensors d Lattice := ⟨(T (i+1)).K 0,(T (i+1)).F 0,0⟩
    let W := scalarCorrectionRow (by omega : 0 < d) (planeCorrection φ L A₀ 2 0)
    let W' := scalarCorrectionRow (by omega : 0 < d) (planeCorrection φ L A₁ 2 0)
    let Δ := driftStripNorm (κ (i+1)-κ i) h +
      driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0)
    have hLocK (j : ℕ) : IsDriftScalar F h 0 (κ j) :=
      leading_isDriftScalar le_rfl (hForm j) (hTraj j).2.1 (hLoc j)
    have hΔ : Δ ≠ ∞ := ENNReal.add_ne_top.mpr
      ⟨DriftSchur.stripNorm_finite hh (DriftSchur.weighted_sub (hLocK (i+1)).1 (hLocK i).1)
        (fun x => congrArg₂ (· - ·) (even_of_turn (fun x => ((hLocK (i+1)).2.2.1 x).1) x)
          (even_of_turn (fun x => ((hLocK i).2.2.1 x).1) x)),
        (tensor_sub_local ((hLoc (i+1)).2.1 0) ((hLoc i).2.1 0)).1.ne⟩
    have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
        IsDriftTensor h (A₀.entry m) ∧ IsDriftTensor h (A₁.entry m) ∧
        driftTensorNorm r h (A₀.entry m) ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h (A₁.entry m) ≤ ENNReal.ofReal U := by
      rcases hm with rfl | rfl
      · exact ⟨(hLoc i).2.1 0,(hLoc (i+1)).2.1 0,hf,hf'⟩
      · exact ⟨zero_tensor_local d 6 h,zero_tensor_local d 6 h,
          by simp [A₀,DriftTensors.entry],by simp [A₁,DriftTensors.entry]⟩
    have hReg' := (reg (κ i) (κ (i+1)) A₀ A₁
      (leading_isDriftScalar (by linarith) (hForm i) (hTraj i).2.1 (hLoc i))
      (leading_isDriftScalar (by linarith) (hForm (i+1)) (hTraj (i+1)).2.1 (hLoc (i+1)))
      (hTraj i).2.1 (hTraj (i+1)).2.1 2 (.inl rfl) hIn).2.2 0
    have hNorm : driftTensorNorm r c (planeCorrection φ L A₁ 2 0 -
        planeCorrection φ L A₀ 2 0) ≤ ENNReal.ofReal (R*Δ.toReal) := by
      rw [ENNReal.ofReal_mul hR.le,ENNReal.ofReal_toReal hΔ]
      simpa [A₀,A₁,Δ] using hReg'.2
    have hStrip := (scalarCorrectionRow_strip (by omega : 0 < d) hh hhc
      (mul_nonneg hR.le ENNReal.toReal_nonneg) _ hNorm).2
    change driftStripNorm (W'-W) h ≤ _ at hStrip
    rw [show R*Δ.toReal*DriftHighPrediction.latticeExpSum (c-2*h) = Q*Δ.toReal by
      dsimp [Q]; ring] at hStrip
    have hAff := aff (mul_nonneg hQ ENNReal.toReal_nonneg) (DriftSchur.weighted_sub hWs' hWs)
      (fun x => congrArg₂ (· - ·) (hWe' x) (hWe x)) hStrip
    rw [affine_sub_of_moments (scalar_affine_moment hh hWs' hWe')
      (scalar_affine_moment hh hWs hWe),← hα',← hα] at hAff
    refine (ENNReal.ofReal_le_ofReal hAff).trans ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hP.le hQ),ENNReal.ofReal_toReal hΔ]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by dsimp [C]; nlinarith)) zero_le

end SigmaModel.DriftMapOneStepBounds

