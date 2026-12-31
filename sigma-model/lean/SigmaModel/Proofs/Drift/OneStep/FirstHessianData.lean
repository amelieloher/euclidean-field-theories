module

public import SigmaModel.Proofs.Drift.OneStep.FirstHessianCoefficient
public import SigmaModel.Proofs.Drift.OneStep.SharpFirstDirection
public import SigmaModel.Proofs.Drift.OneStep.PlaneCorrectionBounds
public import SigmaModel.Proofs.Drift.OneStep.ScalarRecursionEstimate
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.MapContraction.Norms
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.OneStep.OrderZero
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Upper estimate for the first Hessian coefficient

L2387–L2390 and L2412–L2415. The sharp scalar direction estimate
and bounded leading quartic correction control the next first
Hessian with constants independent of its current size.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftMapRegularity

/-- Qualitative finiteness of the full localized time jet. -/
theorem seriesNorm_finite_of_local {d : ℕ} {h : ℝ} (hh : 0 < h)
    {T : DriftSeries d Lattice} (hT : IsDriftJetLocal h T) :
    driftSeriesNorm h T ⟨0,0,0⟩ ≠ ∞ := by
  unfold driftSeriesNorm
  simp only [Pi.zero_apply, sub_zero]
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨?_, ?_⟩, hT.2.2.1.ne⟩
  · refine ENNReal.sum_ne_top.mpr fun j _ => ?_
    obtain ⟨k, hk, hs, _, hSym⟩ := hT.1 j
    rw [hk, show convKer k 0 = k by funext x; simp [convKer]]
    exact DriftSchur.stripNorm_finite hh hs (even_of_turn fun x => (hSym x).1)
  · exact ENNReal.sum_ne_top.mpr fun j _ => ((hT.2.1 j).1.ne)

/-- The localized rows carry the scalar inputs needed by the scalar estimates. -/
theorem localized_row_data {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (j : Fin 3) :
    Summable (fun x => |T.K j 0 x| * Real.exp (h * latticeSize x)) ∧
    (∑' x, T.K j 0 x) = 0 ∧
    (∀ x, T.K j 0 (quarterTurn x) = T.K j 0 x ∧ T.K j 0 (swapAxes x) = T.K j 0 x) := by
  obtain ⟨k, hk, hs, hz, hSym⟩ := hT.1 j
  rw [hk, show convKer k 0 = k by funext x; simp [convKer]]
  exact ⟨hs, hz, hSym⟩

theorem first_hessian_data (hSchur : DriftSchurBounds.Stmt)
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
          driftStripNorm (κ (i+1)) h ≤ ENNReal.ofReal U →
          driftTensorNorm (fun x y => euclNorm (y-x)) h ((T i).F 0) ≤ ENNReal.ofReal U →
          let W := scalarCorrectionRow (d := d) (by omega : 0 < d)
            (planeCorrection φ L ⟨(T i).K 0,(T i).F 0,0⟩ 2 0)
          ∃ D : Lattice → ℝ,
            (∀ x, Filter.Tendsto (fun s => squareSchurDirection φ L s (κ i) ((T i).K 1 0) 1
              ((DriftWard.squarePeriods s).proj x)) Filter.atTop (nhds (D x))) ∧
            Summable (fun x => |D x| * Real.exp (h*latticeSize x)) ∧
            (∀ x, D (-x) = D x) ∧ driftAffine D = 0 ∧
            driftStripNorm D h ≤ ENNReal.ofReal (1/4) * driftStripNorm ((T i).K 1 0) h ∧
            Summable (fun x => |W x| * Real.exp (h*latticeSize x)) ∧
            (∀ x, W (-x) = W x) ∧ driftStripNorm W h ≤ ENNReal.ofReal C ∧
            α i = driftAffine W ∧
            (T (i+1)).K 1 0 = D + W - α i • (T (i+1)).K 0 0 ∧
            driftStripNorm ((T (i+1)).K 1 0) h ≤
              ENNReal.ofReal (1/4) * driftStripNorm ((T i).K 1 0) h + ENNReal.ofReal C := by
  obtain ⟨hD, hhD, sharp⟩ := sharp_first_direction hSchur φ hφ F
  obtain ⟨cR, hR, hcR, hhR, reg⟩ := plane_correction_bounds hReg d hd φ hφ F
  obtain ⟨cS, hS, hcS, hhS, _, setup⟩ := scalar_parameters φ hφ F
  obtain ⟨hF, hhF, _, fold⟩ := hFold d hd φ hφ F
  refine ⟨min (cR/4) (min hD (min hR (min hS hF))), lt_min (by positivity)
    (lt_min hhD (lt_min hhR (lt_min hhS hhF))), fun h hh hr => ?_⟩
  have hhcR : 2*h < cR := by linarith [hr.trans (min_le_left _ _)]
  have hrate := hr.trans (min_le_right _ _)
  obtain ⟨LD, sharp⟩ := sharp h hh (hrate.trans (min_le_left _ _))
  have hrate' := hrate.trans (min_le_right _ _)
  obtain ⟨εR, _, LR, reg⟩ := reg h hh (hrate'.trans (min_le_left _ _))
  have hrate'' := hrate'.trans (min_le_right _ _)
  obtain ⟨εS, B, hεS, hB, LS, setup⟩ := setup h hh (hrate''.trans (min_le_left _ _))
  obtain ⟨LF, _, fold⟩ := fold h hh (hrate''.trans (min_le_right _ _))
  refine ⟨max LD (max LR (max LS LF)), fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right LD (max LR (max LS LF))).trans hL
  have hL'' := (le_max_right LR (max LS LF)).trans hL'
  obtain ⟨Ag, hg, setup⟩ := setup L ((le_max_left _ _).trans hL'')
  obtain ⟨R, hRpos, reg⟩ := reg L ((le_max_left _ _).trans hL') U hU
  obtain ⟨A, hA, upper⟩ := scalar_recursion_upper hh
  let B₀ := U + R * DriftHighPrediction.latticeExpSum (cR-2*h)
  have hB₀ : 0 < B₀ := add_pos_of_pos_of_nonneg hU
    (mul_nonneg hRpos.le (tsum_nonneg fun _ => Real.exp_nonneg _))
  refine ⟨B₀ + A*B₀^2, by positivity, ?_⟩
  intro κ C₀ a T M α ζ hForm _ hTraj hLoc i hκN hFN
  let k := κ i
  let v := (T i).K 1 0
  let q := (T (i+1)).K 0 0
  let k' := (T (i+1)).K 1 0
  have hrow := trajectory_leading_row hTraj
  have hk : IsDriftScalar F h 0 k :=
    leading_isDriftScalar le_rfl (hForm i) (hTraj i).2.1 (hLoc i)
  have hv := localized_row_data (hLoc i) 1
  obtain ⟨D,hDL,hDS,hDE,hDA,hDN⟩ := sharp L ((le_max_left _ _).trans hL) k v hk hv.1
    hv.2.1 hv.2.2 (hTraj i).2.2.2.1
  let T₀ : DriftTensors d Lattice := ⟨(T i).K 0, (T i).F 0, 0⟩
  have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor h (T₀.entry m) ∧ IsDriftTensor h (T₀.entry m) ∧
      driftTensorNorm (fun x y => euclNorm (y-x)) h (T₀.entry m) ≤ ENNReal.ofReal U ∧
      driftTensorNorm (fun x y => euclNorm (y-x)) h (T₀.entry m) ≤ ENNReal.ofReal U := by
    rcases hm with rfl | rfl
    · exact ⟨(hLoc i).2.1 0, (hLoc i).2.1 0, hFN, hFN⟩
    · exact ⟨zero_tensor_local d 6 h, zero_tensor_local d 6 h,
        by simp [T₀, DriftTensors.entry], by simp [T₀, DriftTensors.entry]⟩
  have hκR : IsDriftScalar F (h/2) εR k :=
    leading_isDriftScalar (by linarith) (hForm i) (hTraj i).2.1 (hLoc i)
  obtain ⟨hPlane, _, hReg⟩ := reg k k T₀ T₀ hκR hκR (hTraj i).2.1 (hTraj i).2.1
    2 (.inl rfl) hIn
  let W := scalarCorrectionRow (d := d) (by omega) (planeCorrection φ L T₀ 2 0)
  have hW := scalarCorrectionRow_strip (by omega : 0 < d) hh hhcR hRpos.le _
    (hReg 0).1
  let N := driftSeriesNorm h (T i) ⟨0,0,0⟩
  let U' := N.toReal+1
  have hU' : 0 < U' := by dsimp [U']; positivity
  obtain ⟨E,c,hE,hc,fold⟩ := fold L ((le_max_right _ _).trans hL'') hDy U' hU'
  have hn : N ≤ ENNReal.ofReal U' := by
    exact (ENNReal.ofReal_toReal (seriesNorm_finite_of_local hh (hLoc i))).ge.trans
      (ENNReal.ofReal_le_ofReal (by dsimp [U']; linarith))
  have hJet := fold k (T i) (M i) (hForm i) (hTraj i).2.2.2.2.2.2.2.2
    (hTraj i).2.1 (hLoc i) hn (hTraj i).2.2.2.2.2.1
  have hPos := time_path_positive hg hh hεS (div_pos hcS (by exact_mod_cast NeZero.pos L))
    (show 0 ≤ B*(L:ℝ)^2 by positivity) setup (T i) (hLoc i)
    (by rw [hrow]; exact hForm i) (hTraj i).2.2.2.1 (hTraj i).2.2.2.2.1
  have hEq := first_hessian_coefficient (by omega : 0 < d) hg hh (T i) (T (i+1)) (hLoc i)
    (hLoc (i+1)) (M i) hE.le hc (hTraj i).2.2.2.2.2.2.1 hJet hPos D
    (by simpa only [hrow] using hDL) _ hPlane
  have heq : k' = D + W - α i • q := hEq
  have hq := localized_row_data (hLoc (i+1)) 0
  have hk' := localized_row_data (hLoc (i+1)) 1
  have hqE := even_of_turn fun x => (hq.2.2 x).1
  have hk'E := even_of_turn fun x => (hk'.2.2 x).1
  change ∀ x, q (-x) = q x at hqE
  change ∀ x, k' (-x) = k' x at hk'E
  have hWE (x : Lattice) : W (-x) = W x := by
    have hw (x : Lattice) : W x = k' x - D x + α i * q x := by
      have h := congrFun heq x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    rw [hw (-x), hw x, hk'E x, hDE x, hqE x]
  have hqN : driftStripNorm q h ≤ ENNReal.ofReal B₀ := by
    change driftStripNorm ((T (i+1)).K 0 0) h ≤ _
    rw [hrow]
    exact hκN.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right
      (mul_nonneg hRpos.le (tsum_nonneg fun _ => Real.exp_nonneg _))))
  have hWN : driftStripNorm W h ≤ ENNReal.ofReal B₀ :=
    hW.2.trans (ENNReal.ofReal_le_ofReal (by dsimp [B₀]; linarith))
  have hSList : ∀ f ∈ [D, W, q, k'], Summable (fun x => |f x| * Real.exp (h * latticeSize x)) := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hDS
    · exact hW.1
    · exact hq.1
    · exact hk'.1
  have hEList : ∀ f ∈ [D,W,q,k'], ∀ x, f (-x) = f x := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hDE
    · exact hWE
    · exact hqE
    · exact hk'E
  have hα := affine_coefficient_identification hh
    (D := D) (R := W) (k := k') (q := q) (a := α i)
    (fun f hf => hSList f (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; tauto))
    (fun f hf => hEList f (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; tauto)) hDA
    (hTraj (i+1)).2.2.2.1 (hTraj (i+1)).2.2.1 heq
  have heq' := heq
  rw [hα] at heq'
  refine ⟨D,hDL,hDS,hDE,hDA,hDN,hW.1,hWE,?_,hα,heq,?_⟩
  · exact hWN.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA.le (sq_nonneg B₀)]))
  · exact upper D W q k' B₀ (driftStripNorm v h) hB₀ hSList hEList hDN hWN hqN heq'

end SigmaModel.DriftMapOneStepBounds
