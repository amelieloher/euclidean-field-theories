module

public import SigmaModel.Proofs.Drift.OneStep.FirstHessianData
public import SigmaModel.Proofs.Drift.OneStep.SchurFirstDifference
import SigmaModel.Proofs.Drift.OneStep.NormalizedScalar
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.OneStep.OrderZero
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Consecutive first Hessian coefficient comparison

L2418–L2420. The leading scalar and quartic differences charge
the change of the scalar derivative and of its normalized
Gaussian correction.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem first_hessian_difference (hSchur : DriftSchurBounds.Stmt)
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
          driftStripNorm (κ (i+2)) h ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T (i+1)).F 0) ≤ ENNReal.ofReal U →
          driftStripNorm ((T i).K 1 0) h ≤ ENNReal.ofReal U →
          driftStripNorm ((T (i+2)).K 1 0-(T (i+1)).K 1 0) h ≤
            ENNReal.ofReal (1/4) * driftStripNorm ((T (i+1)).K 1 0-(T i).K 1 0) h +
              ENNReal.ofReal C * (driftStripNorm (κ (i+1)-κ i) h +
                driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0)) := by
  obtain ⟨h₁,hh₁,data⟩ := first_hessian_data hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₂,hh₂,schur⟩ := schur_first_direction_difference hSchur φ hφ F
  obtain ⟨c,h₃,hc,hh₃,reg⟩ := plane_correction_bounds hReg d hd φ hφ F
  obtain ⟨hS,hhS,hSest⟩ := leading_hessian_bounds hSchur φ hφ F
  refine ⟨min hS (min (c/4) (min h₁ (min h₂ h₃))), lt_min hhS (lt_min (by positivity)
    (lt_min hh₁ (lt_min hh₂ hh₃))), fun h hh hr => ?_⟩
  obtain ⟨LS,hSest⟩ := hSest h hh (hr.trans (min_le_left _ _))
  have hr := hr.trans (min_le_right _ _)
  have hc' : 2*h < c := by linarith [hr.trans (min_le_left _ _)]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁,data⟩ := data h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₂,schur⟩ := schur h hh (hr''.trans (min_le_left _ _))
  obtain ⟨ε,_,L₃,reg⟩ := reg h hh (hr''.trans (min_le_right _ _))
  refine ⟨max LS (max L₁ (max L₂ L₃)), fun L _ hL hDy U hU => ?_⟩
  have hLS : LS ≤ L := (le_max_left _ _).trans hL
  have hL := (le_max_right LS (max L₁ (max L₂ L₃))).trans hL
  have hL' := (le_max_right L₁ (max L₂ L₃)).trans hL
  obtain ⟨B,hB,data⟩ := data L ((le_max_left _ _).trans hL) hDy U hU
  obtain ⟨A,hA,schur⟩ := schur L ((le_max_left _ _).trans hL') U hU
  obtain ⟨R,hR,reg⟩ := reg L ((le_max_right _ _).trans hL') U hU
  obtain ⟨P,hP,normDiff⟩ := normalizedStrip_diff_le hh
  let B₀ := B+U
  let R₀ := R * DriftHighPrediction.latticeExpSum (c-2*h)
  have hR₀ : 0 < R₀ := mul_pos hR (DriftHighPrediction.latticeExpSum_pos (by linarith))
  let C := A + (1+P*B₀)*R₀ + P*B₀/4
  refine ⟨C, by dsimp [C,B₀]; positivity, ?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i r hκ₁ hκ₂ hF₀ hF₁ hV
  obtain ⟨D,hDL,hDS,hDE,hDA,hDN,hWS,hWE,hWN,hα,hEq,_⟩ :=
    data κ C₀ a T M α ζ hForm hFree hTraj hLoc i hκ₁ hF₀
  obtain ⟨D',hDL',hDS',hDE',hDA',hDN',hWS',hWE',hWN',hα',hEq',_⟩ :=
    data κ C₀ a T M α ζ hForm hFree hTraj hLoc (i+1) hκ₂ hF₁
  let k := κ i
  let k' := κ (i+1)
  let v := (T i).K 1 0
  let v' := (T (i+1)).K 1 0
  let v'' := (T (i+2)).K 1 0
  let q := κ (i+1)
  let q' := κ (i+2)
  let A₀ : DriftTensors d Lattice := ⟨(T i).K 0,(T i).F 0,0⟩
  let A₁ : DriftTensors d Lattice := ⟨(T (i+1)).K 0,(T (i+1)).F 0,0⟩
  let W := scalarCorrectionRow (d := d) (by omega : 0 < d) (planeCorrection φ L A₀ 2 0)
  let W' := scalarCorrectionRow (d := d) (by omega : 0 < d) (planeCorrection φ L A₁ 2 0)
  let Δ := driftStripNorm (k'-k) h + driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0)
  have hΔf : Δ ≠ ∞ := by
    refine ENNReal.add_ne_top.mpr ⟨?_, (tensor_sub_local ((hLoc (i+1)).2.1 0)
      ((hLoc i).2.1 0)).1.ne⟩
    have hk := leading_isDriftScalar (ε := 0) le_rfl (hForm i) (hTraj i).2.1 (hLoc i)
    have hk' := leading_isDriftScalar (ε := 0) le_rfl (hForm (i+1)) (hTraj (i+1)).2.1 (hLoc (i+1))
    exact DriftSchur.stripNorm_finite hh (DriftSchur.weighted_sub hk'.1 hk.1)
      (fun x => congrArg₂ (· - ·)
        (even_of_turn (fun x => (hk'.2.2.1 x).1) x) (even_of_turn (fun x => (hk.2.2.1 x).1) x))
  have hrow := trajectory_leading_row hTraj
  have hv := localized_row_data (hLoc i) 1
  have hv' := localized_row_data (hLoc (i+1)) 1
  have hq := localized_row_data (hLoc (i+1)) 0
  have hq' := localized_row_data (hLoc (i+2)) 0
  have hs : ∀ x ∈ [v,v',D,D'], Summable (fun x' => |x x'| * Real.exp (h*latticeSize x')) := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hv.1
    · exact hv'.1
    · exact hDS
    · exact hDS'
  have hAff : driftAffine k = driftAffine k' := by
    change driftAffine (κ i) = driftAffine (κ (i+1))
    rw [← hrow i, ← hrow (i+1), (hTraj i).2.2.1, (hTraj (i+1)).2.2.1]
  have hz (x) (hx : x ∈ [v,v']) : ∑' y, x y = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hv.2.1
    · exact hv'.2.1
  have hsym (x) (hx : x ∈ [v,v']) : ∀ y,
      x (quarterTurn y) = x y ∧ x (swapAxes y) = x y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hv.2.2
    · exact hv'.2.2
  have hDEs (x) (hx : x ∈ [D,D']) : ∀ y, x (-y) = x y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact hDE
    · exact hDE'
  have hdif := schur k k' v v' D D'
    (leading_isDriftScalar le_rfl (hForm i) (hTraj i).2.1 (hLoc i))
    (leading_isDriftScalar le_rfl (hForm (i+1)) (hTraj (i+1)).2.1 (hLoc (i+1)))
    (hForm i) (hForm (i+1)) hAff hs hz hsym
    (hTraj i).2.2.2.1 (hTraj (i+1)).2.2.2.1 hDEs hV hDL hDL'
  have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor h (A₀.entry m) ∧ IsDriftTensor h (A₁.entry m) ∧
      driftTensorNorm r h (A₀.entry m) ≤ ENNReal.ofReal U ∧
      driftTensorNorm r h (A₁.entry m) ≤ ENNReal.ofReal U := by
    rcases hm with rfl | rfl
    · exact ⟨(hLoc i).2.1 0,(hLoc (i+1)).2.1 0,hF₀,hF₁⟩
    · exact ⟨zero_tensor_local d 6 h,zero_tensor_local d 6 h,
        by simp [A₀,DriftTensors.entry],by simp [A₁,DriftTensors.entry]⟩
  have hreg := (reg k k' A₀ A₁
    (leading_isDriftScalar (by linarith) (hForm i) (hTraj i).2.1 (hLoc i))
    (leading_isDriftScalar (by linarith) (hForm (i+1)) (hTraj (i+1)).2.1 (hLoc (i+1)))
    (hTraj i).2.1 (hTraj (i+1)).2.1 2 (.inl rfl) hIn).2.2 0
  have hreg' : driftTensorNorm r c (planeCorrection φ L A₁ 2 0 -
      planeCorrection φ L A₀ 2 0) ≤ ENNReal.ofReal (R*Δ.toReal) := by
    rw [ENNReal.ofReal_mul hR.le, ENNReal.ofReal_toReal hΔf]
    simpa [A₀,A₁,Δ] using hreg.2
  have hRow := scalarCorrectionRow_strip (by omega : 0 < d) hh hc'
    (mul_nonneg hR.le ENNReal.toReal_nonneg) _ hreg'
  have hRow' : driftStripNorm (W'-W) h ≤ ENNReal.ofReal R₀ * Δ := by
    have he : W'-W = scalarCorrectionRow (by omega : 0 < d)
        (planeCorrection φ L A₁ 2 0-planeCorrection φ L A₀ 2 0) := rfl
    rw [he]
    refine hRow.2.trans_eq ?_
    rw [show R*Δ.toReal*DriftHighPrediction.latticeExpSum (c-2*h) = R₀*Δ.toReal by dsimp [R₀]; ring,
      ENNReal.ofReal_mul hR₀.le, ENNReal.ofReal_toReal hΔf]
  have hqN : driftStripNorm q' h ≤ ENNReal.ofReal B₀ :=
    hκ₂.trans (ENNReal.ofReal_le_ofReal (by dsimp [B₀]; linarith))
  have hWN' : driftStripNorm W h ≤ ENNReal.ofReal B₀ :=
    hWN.trans (ENNReal.ofReal_le_ofReal (by dsimp [B₀]; linarith))
  have hs' : ∀ w ∈ [W,W',q,q'], Summable (fun x => |w x| * Real.exp (h*latticeSize x)) := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hWS
    · exact hWS'
    · simpa only [q,← hrow (i+1)] using hq.1
    · simpa only [q',← hrow (i+2)] using hq'.1
  have he' : ∀ w ∈ [W,W',q,q'], ∀ x, w (-x) = w x := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hWE
    · exact hWE'
    · change ∀ x, κ (i+1) (-x) = κ (i+1) x
      rw [← hrow (i+1)]
      exact even_of_turn (fun x => (hq.2.2 x).1)
    · change ∀ x, κ (i+2) (-x) = κ (i+2) x
      rw [← hrow (i+2)]
      exact even_of_turn (fun x => (hq'.2.2 x).1)
  have hNdiff := normDiff W W' q q' B₀ (R₀*Δ.toReal)
    (by dsimp [B₀]; positivity) (by positivity) hs' he' hqN hWN'
    (by rwa [ENNReal.ofReal_mul hR₀.le, ENNReal.ofReal_toReal hΔf])
  have hqD : driftStripNorm (q'-q) h ≤ ENNReal.ofReal (1/4) * driftStripNorm (k'-k) h := by
    have h := (hSest L hLS κ C₀ a T M α ζ hForm hFree hTraj hLoc i).2
    simpa [driftJetPartDistance,hrow,q,q',k,k'] using h
  have hEq₀ : v' = D+W-driftAffine W • q := by
    simpa only [hα,hrow] using hEq
  have hEq₁ : v'' = D'+W'-driftAffine W' • q' := by
    simpa only [hα',hrow] using hEq'
  let Z := (W'-driftAffine W' • q')-(W-driftAffine W • q)
  have hZs : Summable (fun x => |Z x| * Real.exp (h*latticeSize x)) :=
    DriftSchur.weighted_sub
      (DriftSchur.weighted_sub hWS' (scalar_weighted_smul (hs' q' (by simp)) _))
      (DriftSchur.weighted_sub hWS (scalar_weighted_smul (hs' q (by simp)) _))
  have hZe (x : Lattice) : Z (-x) = Z x := by
    change W' (-x) - driftAffine W' * q' (-x) - (W (-x) - driftAffine W * q (-x)) =
      W' x - driftAffine W' * q' x - (W x - driftAffine W * q x)
    rw [show W' (-x) = W' x from hWE' x,show W (-x) = W x from hWE x,
      he' q (by simp) x,he' q' (by simp) x]
  have hDδ := DriftSchur.weighted_sub hDS' hDS
  have hDδe (x : Lattice) : (D'-D) (-x) = (D'-D) x := congrArg₂ (· - ·) (hDE' x) (hDE x)
  change driftStripNorm (v''-v') h ≤ _
  have he : v''-v' = (D'-D)+Z := by rw [hEq₀,hEq₁]; dsimp [Z]; abel
  rw [he]
  refine (stripNorm_add_le hh hDδ hZs hDδe hZe).trans ((add_le_add hdif hNdiff).trans ?_)
  have hkΔ : driftStripNorm (k'-k) h ≤ Δ := le_add_of_nonneg_right zero_le
  have h₂ : ENNReal.ofReal (1+P*B₀) * ENNReal.ofReal (R₀*Δ.toReal) ≤
      ENNReal.ofReal ((1+P*B₀)*R₀) * Δ := by
    rw [ENNReal.ofReal_mul hR₀.le, ENNReal.ofReal_toReal hΔf, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1+P*B₀)]
  have h₃ : ENNReal.ofReal (P*B₀)*driftStripNorm (q'-q) h ≤
      ENNReal.ofReal (P*B₀/4)*Δ := by
    refine (mul_le_mul_of_nonneg_left
      (hqD.trans (mul_le_mul_of_nonneg_left hkΔ zero_le)) zero_le).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ P*B₀)]
    congr 2
    ring
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hkΔ zero_le))
    (add_le_add h₂ h₃)).trans_eq ?_
  dsimp only [C]
  rw [ENNReal.ofReal_add (by positivity : 0 ≤ A+(1+P*B₀)*R₀) (by positivity),
    ENNReal.ofReal_add hA.le (by positivity : 0 ≤ (1+P*B₀)*R₀), add_mul, add_mul]
  simp only [add_mul, Δ, k, k', v, v']
  abel

end SigmaModel.DriftMapOneStepBounds

