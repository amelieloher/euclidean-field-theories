module

public import SigmaModel.Proofs.Drift.OneStep.FirstQuarticCoefficient
public import SigmaModel.Proofs.Drift.OneStep.FirstQuarticDiagonal
public import SigmaModel.Proofs.Drift.OneStep.CorrectionDirectionComparison
public import SigmaModel.Proofs.Drift.OneStep.TrajectoryJetBound
public import SigmaModel.Proofs.Drift.OneStep.UnitPlaneLimit
public import SigmaModel.Proofs.Drift.OneStep.QuarticJetLimit
import SigmaModel.Proofs.Drift.OneStep.QuarticDifference
import SigmaModel.Proofs.Drift.OneStep.Symmetry
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.OneStep.OrderZero
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Unnormalized first quartic coefficient bounds

L2400–L2402 and L2418. The first quartic direction gives the
sharp prediction. The lower-order derivative and second
correction obey uniform bounds at the preceding coefficient norms.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep DriftMapRegularity

theorem first_quartic_raw_bounds (hReg : DriftMapRegularity.Stmt)
    (hHigh : DriftHighPrediction.Stmt) (hFold : DriftMapFoldingJets.Stmt)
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
            let r := fun x y => euclNorm (y-x)
            let W (i : ℕ) := (T (i+1)).F 1+α i • (T (i+1)).F 0
            (∀ k < (4 : Fin 6), N i k ≤ ENNReal.ofReal U ∧ N (i+1) k ≤ ENNReal.ofReal U) →
            driftTensorNorm r h (W i) ≤ ENNReal.ofReal (1/4)*N i 4+ENNReal.ofReal C ∧
              (N i 4 ≤ ENNReal.ofReal U →
                driftTensorNorm r h (W (i+1)-W i) ≤ ENNReal.ofReal (1/4)*δ i 4+
                  ENNReal.ofReal C*∑ k ∈ Finset.univ.filter (· < (4:Fin 6)),δ i k) := by
  obtain ⟨h₁,hh₁,high⟩ := folded_prediction_diagonal hHigh d hd φ hφ F
  obtain ⟨c,h₂,hc,hh₂,corr⟩ := correction_direction_comparison hReg d hd φ hφ F
  obtain ⟨h₃,hh₃,stat⟩ := square_corrections_bounds hReg d hd φ hφ F
  obtain ⟨b,h₄,hb,hh₄,_,setup⟩ := scalar_parameters φ hφ F
  obtain ⟨h₅,hh₅,fold⟩ := trajectory_jet_bound hFold d hd φ hφ F
  refine ⟨min c (min h₁ (min h₂ (min h₃ (min h₄ h₅)))),lt_min hc
    (lt_min hh₁ (lt_min hh₂ (lt_min hh₃ (lt_min hh₄ hh₅)))),fun h hh hr => ?_⟩
  have hhC := hr.trans (min_le_left _ _)
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨εH,_,L₁,high⟩ := high h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₂,corr⟩ := corr h hh (hr''.trans (min_le_left _ _))
  have hr''' := hr''.trans (min_le_right _ _)
  obtain ⟨εR,_,L₃,stat⟩ := stat h hh (hr'''.trans (min_le_left _ _))
  have hr₄ := hr'''.trans (min_le_right _ _)
  obtain ⟨ε,R,hε,hR,L₄,setup⟩ := setup h hh (hr₄.trans (min_le_left _ _))
  obtain ⟨L₅,fold⟩ := fold h hh (hr₄.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ (max L₃ (max L₄ L₅))),fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ (max L₃ (max L₄ L₅)))).trans hL
  have hL'' := (le_max_right L₂ (max L₃ (max L₄ L₅))).trans hL'
  have hL''' := (le_max_right L₃ (max L₄ L₅)).trans hL''
  obtain ⟨B,hB,high⟩ := high L ((le_max_left _ _).trans hL)
  obtain ⟨A,hA,corr⟩ := corr L ((le_max_left _ _).trans hL') U hU
  obtain ⟨D,hD,stat⟩ := stat L ((le_max_left _ _).trans hL'') U hU
  obtain ⟨Ag,hg,setup⟩ := setup L ((le_max_left _ _).trans hL''')
  have hbL : 0 < b/(L:ℝ) := div_pos hb (by exact_mod_cast NeZero.pos L)
  have hRL : 0 ≤ R*(L:ℝ)^2 := by positivity
  let C := B*U+A*U+D+B+A*(2*U+1)+D
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i N δ r W hPrev
  have hrow := trajectory_leading_row hTraj
  have hClass (j : ℕ) : IsForm F ((T j).K 0 0) := by rw [hrow]; exact hForm j
  have hCov (j : ℕ) : (ordinaryGrid φ L).IsCovariance ((T j).K 0 0) (C₀ j) := by
    rw [hrow]
    exact hFree.cov j
  have hAff (j : ℕ) : driftAffine ((T j).K 0 0) = 1 := (hTraj j).2.2.1
  have hK (j : ℕ) : IsDriftScalar F h 0 (κ j) :=
    leading_isDriftScalar le_rfl (hForm j) (hTraj j).2.1 (hLoc j)
  have hKH (j : ℕ) : IsDriftScalar F (h/4) εH (κ j) :=
    leading_isDriftScalar (by linarith) (hForm j) (hTraj j).2.1 (hLoc j)
  have hKR (j : ℕ) : IsDriftScalar F (h/2) εR (κ j) :=
    leading_isDriftScalar (by linarith) (hForm j) (hTraj j).2.1 (hLoc j)
  have hF₀ (j : ℕ) (hj : j ∈ [i,i+1]) :
      driftTensorNorm r h ((T j).F 0) ≤ ENNReal.ofReal U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · simpa [N,driftJetPartDistance,r] using (hPrev 1 (by decide)).1
    · simpa [N,driftJetPartDistance,r] using (hPrev 1 (by decide)).2
  have hG₀ (j : ℕ) (hj : j ∈ [i,i+1]) :
      driftTensorNorm r h (T j).G ≤ ENNReal.ofReal U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · simpa [N,driftJetPartDistance,r] using (hPrev 3 (by decide)).1
    · simpa [N,driftJetPartDistance,r] using (hPrev 3 (by decide)).2
  have hK₁ (j : ℕ) (hj : j ∈ [i,i+1]) :
      driftStripNorm ((T j).K 1 0) h ≤ ENNReal.ofReal U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · simpa [N,driftJetPartDistance] using (hPrev 2 (by decide)).1
    · simpa [N,driftJetPartDistance] using (hPrev 2 (by decide)).2
  let raw (j s : ℕ) : DriftTensor d (Site (s+3) (s+3)) 4 :=
    fun I w => deriv (fun t => driftSquareMap φ L (s+3) ((T j).eval t) t 4 I w) 0
  let V (j : ℕ) := localized_series_direction (T j) (hLoc j) 1 (hTraj j).2.2.2.1
    ((T j).F 1) ((hLoc j).2.1 1)
  let H (j s : ℕ) := squareCorrections φ L s ((T j).eval 0) 4 1
  let J (j s : ℕ) := squareCorrectionDerivative (L := L) φ s ((T j).eval 0) (V j) 4 0
  have hRaw (j s : ℕ) : raw j s = J j s+H j s :=
    square_first_quartic_coefficient hg hh hε hbL hRL setup (T j) (hLoc j) (hClass j)
      (hTraj j).2.2.2.1 (hTraj j).2.2.2.2.1 s
  have hLim (j : ℕ) (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
      Tendsto (fun s => raw j s ((squarePeriods s).proj ∘ I) w) atTop (𝓝 (W j I w)) := by
    obtain ⟨E,c',hE,hc',hJet⟩ := fold L ((le_max_right _ _).trans hL''') hDy
      κ a T M α ζ hForm hTraj hLoc j
    have h := quartic_finite_jet_limit hE.le hc' hJet 1 I w hw
    simp only [driftMapTimeJet,matching_quartic_entry (hTraj j).2.2.2.2.2.2.1] at h
    simpa [raw,W,iteratedDeriv_one] using h
  have hWard (j s : ℕ) :
      HasDriftWardAt ((V j).tensors.fold (Periods.square (L*(s+3)) (L*(s+3)))) 3 := by
    have hs : 3 ≤ L*(s+3) :=
      (by omega : 3 ≤ s+3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
    simpa [V,localized_series_direction,LocalizedCorrectionDirection.tensors,
      ← scalar_row_conv (hLoc j) 1] using (trajectory_square_ward hd hs hh hTraj hForm hLoc j).2
  have hSym (j s : ℕ) (I : Fin 4 → Site (L*(s+3)) (L*(s+3)))
      (w : Fin 4 → Amb d) (p : Equiv.Perm (Fin 4)) :
      let P := Periods.square (L*(s+3)) (L*(s+3))
      driftFoldTensor P ((T j).F 1) (I ∘ p) (w ∘ p) =
        driftFoldTensor P ((T j).F 1) I w := by
    have hs : 3 ≤ L*(s+3) :=
      (by omega : 3 ≤ s+3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
    obtain ⟨_,_,_,_,_,_,_,⟨σ,U',hCoef⟩,_⟩ := hTraj j
    exact (folded_higher_input_symmetry hh hCoef (hLoc j) (hTraj j).1 hs).1 1 I w p
  have hStatic (j j' : ℕ) (hj : j ∈ [i,i+1]) (hj' : j' ∈ [i,i+1]) (s : ℕ) :
      driftTensorNorm (squarePeriods s).dist h (H j s) ≤ ENNReal.ofReal D ∧
      driftTensorNorm (squarePeriods s).dist h (H j' s-H j s) ≤ ENNReal.ofReal D *
        (driftStripNorm (κ j'-κ j) h+driftTensorNorm r h ((T j').F 0-(T j).F 0)+
          driftTensorNorm r h ((T j').G-(T j).G)) := by
    have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
        IsDriftTensor h (((T j).eval 0).entry m) ∧
        IsDriftTensor h (((T j').eval 0).entry m) ∧
        driftTensorNorm r h (((T j).eval 0).entry m) ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h (((T j').eval 0).entry m) ≤ ENNReal.ofReal U := by
      rcases hm with rfl | rfl
      · simp only [eval_zero_coefficients,DriftTensors.entry]
        exact ⟨(hLoc j).2.1 0,(hLoc j').2.1 0,hF₀ j hj,hF₀ j' hj'⟩
      · simp only [eval_zero_coefficients,DriftTensors.entry]
        exact ⟨(hLoc j).2.2,(hLoc j').2.2,hG₀ j hj,hG₀ j' hj'⟩
    simpa [H,eval_zero_coefficients] using stat (κ j) (κ j') ((T j).eval 0) ((T j').eval 0)
      (hKR j) (hKR j') (by rw [eval_zero_coefficients]; exact (hTraj j).2.1)
      (by rw [eval_zero_coefficients]; exact (hTraj j').2.1) (hK j).1 (hK j').1 4
      (.inr (.inl rfl)) hIn s 1
  constructor
  · refine plane_tensor_bound_unit_limit (raw i) (hLim i) fun s => ?_
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let Q := squarePeriods s
    let V₀ := localized_series_direction (T i) (hLoc i) 1 (hTraj i).2.2.2.1 0
      (zero_tensor_local d 4 h)
    let J₀ := squareCorrectionDerivative (L := L) φ s ((T i).eval 0) V₀ 4 0
    let X := driftTensorPrediction (foldKernel P.lift Q.proj ((ordinaryGrid φ L).pred (C₀ i)))
      (driftFoldTensor P ((T i).F 1))
    have hDiag := square_quartic_direction_diagonal hg hh hε hbL hRL setup (T i) (hLoc i)
      (hClass i) (hTraj i).2.2.2.1 (hTraj i).2.2.2.2.1 (C₀ i) (hCov i)
      ((T i).F 1) 0 ((hLoc i).2.1 1) (zero_tensor_local d 4 h) s (by
        simpa using hSym i s)
    have heq : J i s-J₀ = X := by simpa [J,V,V₀,X] using hDiag
    have hPred := high (κ i) (V i).k (C₀ i) (V i).tensors 4 (.inl rfl) (hKH i)
      (hFree.cov i) rfl (V i).hs (even_of_turn fun x => ((V i).hSym x).1)
      (V i).hF (V i).hG P Q (ObsFold.square_coarse φ L (s+3)) (hWard i s) (hSym i s)
    have hPred' : driftTensorNorm Q.dist h X ≤ ENNReal.ofReal (1/4)*N i 4+
        ENNReal.ofReal B*driftStripNorm ((T i).K 1 0) h := by
      simpa [X,N,driftJetPartDistance,V,localized_series_direction,
        LocalizedCorrectionDirection.tensors,DriftTensors.entry,DriftTensors.fold,r] using hPred
    have hCorr := (corr (T i) (T i) (hLoc i) (hLoc i) rfl (hClass i) (hClass i)
      (fun X hX => by
        have he : X = T i := by simpa using hX
        subst X
        exact ⟨hF₀ i (by simp),hG₀ i (by simp)⟩) V₀ V₀ s 4 (.inr (.inl rfl)) 0).1
    have hCorr' : driftTensorNorm Q.dist h J₀ ≤ ENNReal.ofReal (A*U) := by
      rw [ENNReal.ofReal_mul hA.le]
      refine (tensorNorm_rate_mono Q.dist (DriftHighPrediction.dist_nonneg Q) (by decide)
        hhC J₀).trans (hCorr.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
      simpa [V₀,localized_series_direction,LocalizedCorrectionDirection.norm] using hK₁ i (by simp)
    have hStatic' := (hStatic i i (by simp) (by simp) s).1
    have heq' : raw i s = X+J₀+H i s := by rw [hRaw,← heq]; abel
    rw [heq']
    refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add (tensorNorm_add_le _ _ _ _) le_rfl).trans
      ((add_le_add (add_le_add hPred' hCorr') hStatic').trans ?_))
    simp only [add_assoc]
    refine add_le_add le_rfl ?_
    have hb := mul_le_mul_of_nonneg_left (hK₁ i (by simp)) (show 0 ≤ ENNReal.ofReal B by simp)
    rw [← ENNReal.ofReal_mul hB.le] at hb
    refine (add_le_add hb (add_le_add le_rfl le_rfl)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ A*U) hD.le,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ B*U) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp [C]
      linarith [mul_nonneg hA.le (show 0 ≤ 2*U+1 by positivity)])
  · intro hN
    let Δ := ∑ k ∈ Finset.univ.filter (· < (4:Fin 6)),δ i k
    have hΔeq : Δ = driftStripNorm (κ (i+1)-κ i) h+
        driftTensorNorm r h ((T (i+1)).F 0-(T i).F 0)+
        driftStripNorm ((T (i+1)).K 1 0-(T i).K 1 0) h+
        driftTensorNorm r h ((T (i+1)).G-(T i).G) := by
      have hfilter : Finset.univ.filter (· < (4:Fin 6)) = {0,1,2,3} := by decide
      rw [show Δ = ∑ k ∈ Finset.univ.filter (· < (4:Fin 6)),δ i k from rfl,hfilter]
      simp [δ,driftJetPartDistance,hrow,r]
      abel
    refine plane_tensor_bound_unit_limit (fun s => raw (i+1) s-raw i s)
      (fun I w hw => (hLim (i+1) I w hw).sub (hLim i I w hw)) fun s => ?_
    let P := Periods.square (L*(s+3)) (L*(s+3))
    let Q := squarePeriods s
    let f := (T (i+1)).F 1-(T i).F 1
    let k := (T (i+1)).K 1 0-(T i).K 1 0
    let V₀ := localized_series_direction (T (i+1)) (hLoc (i+1)) 1 (hTraj (i+1)).2.2.2.1
      ((T i).F 1) ((hLoc i).2.1 1)
    let J₀ := squareCorrectionDerivative (L := L) φ s ((T (i+1)).eval 0) V₀ 4 0
    let X := driftTensorPrediction (foldKernel P.lift Q.proj
      ((ordinaryGrid φ L).pred (C₀ (i+1)))) (driftFoldTensor P f)
    have hSym' (I : Fin 4 → Site (L*(s+3)) (L*(s+3))) (w : Fin 4 → Amb d)
        (p : Equiv.Perm (Fin 4)) :
        driftFoldTensor P f (I ∘ p) (w ∘ p) = driftFoldTensor P f I w := by
      dsimp only [f]
      rw [foldTensor_sub P hh ((hLoc (i+1)).2.1 1) ((hLoc i).2.1 1)]
      exact congrArg₂ (· - ·) (hSym (i+1) s I w p) (hSym i s I w p)
    have hDiag := square_quartic_direction_diagonal hg hh hε hbL hRL setup
      (T (i+1)) (hLoc (i+1)) (hClass (i+1)) (hTraj (i+1)).2.2.2.1
      (hTraj (i+1)).2.2.2.2.1 (C₀ (i+1)) (hCov (i+1)) ((T (i+1)).F 1) ((T i).F 1)
      ((hLoc (i+1)).2.1 1) ((hLoc i).2.1 1) s hSym'
    have heq : J (i+1) s-J₀ = X := by simpa [J,V,V₀,X,f] using hDiag
    let X₀ := quarticInput k f
    have hW (j : ℕ) : HasDriftWardAt ((quarticInput ((T j).K 1 0) ((T j).F 1)).fold P) 3 :=
      hWard j s
    have hPred := high (κ (i+1)) k (C₀ (i+1)) X₀ 4 (.inl rfl) (hKH (i+1))
      (hFree.cov (i+1)) rfl (DriftSchur.weighted_sub (V (i+1)).hs (V i).hs)
      (fun x => congrArg₂ (· - ·) (even_of_turn (fun x => ((V (i+1)).hSym x).1) x)
        (even_of_turn (fun x => ((V i).hSym x).1) x))
      (tensor_sub_local ((hLoc (i+1)).2.1 1) ((hLoc i).2.1 1)) (zero_tensor_local d 6 h)
      P Q (ObsFold.square_coarse φ L (s+3))
      (folded_difference_ward P hh ((hLoc (i+1)).2.1 1) ((hLoc i).2.1 1)
        (V (i+1)).hs (V i).hs (hW (i+1)) (hW i)) hSym'
    have hPred' : driftTensorNorm Q.dist h X ≤ ENNReal.ofReal (1/4)*δ i 4+
        ENNReal.ofReal B*Δ := by
      have h : driftTensorNorm Q.dist h X ≤ ENNReal.ofReal (1/4)*δ i 4+
          ENNReal.ofReal B*driftStripNorm k h := by
        simpa [X,X₀,quarticInput,DriftTensors.entry,DriftTensors.fold,δ,driftJetPartDistance,f,r]
          using hPred
      refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ zero_le))
      rw [hΔeq]
      exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
    have haff : driftAffine ((T (i+1)).K 0 0) = driftAffine ((T i).K 0 0) := by rw [hAff,hAff]
    have hCorr := (corr (T i) (T (i+1)) (hLoc i) (hLoc (i+1)) haff
      (hClass i) (hClass (i+1)) (fun X hX => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
        rcases hX with rfl | rfl <;> exact ⟨hF₀ _ (by simp),hG₀ _ (by simp)⟩)
      (V i) V₀ s 4 (.inr (.inl rfl)) 0).2
    have hV : (V i).norm ≤ ENNReal.ofReal (2*U) := by
      change driftStripNorm ((T i).K 1 0) h+driftTensorNorm r h ((T i).F 1)+
        driftTensorNorm r h (0 : DriftTensor d Lattice 6) ≤ _
      simp only [tensorNorm_zero,add_zero]
      rw [show 2*U=U+U by ring,ENNReal.ofReal_add hU.le hU.le]
      exact add_le_add (hK₁ i (by simp)) (by simpa [N,driftJetPartDistance,r] using hN)
    have hD₀ : (leading_displacement hh (T i) (T (i+1)) (hLoc i) (hLoc (i+1)) haff).norm ≤ Δ := by
      rw [hΔeq,← hrow i,← hrow (i+1)]
      exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl
    have hD₁ : (V₀.sub hh (V i)).norm ≤ Δ := by
      rw [hΔeq]
      simp only [V₀,V,LocalizedCorrectionDirection.norm,LocalizedCorrectionDirection.sub,
        localized_series_direction,sub_self,tensorNorm_zero,add_zero]
      exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
    have hCorr' : driftTensorNorm Q.dist h (J₀-J i s) ≤ ENNReal.ofReal (A*(2*U+1))*Δ := by
      rw [ENNReal.ofReal_mul hA.le,mul_assoc,
        ENNReal.ofReal_add (by positivity : 0 ≤ 2*U) zero_le_one,
        ENNReal.ofReal_one,add_mul,one_mul]
      refine (tensorNorm_rate_mono Q.dist (DriftHighPrediction.dist_nonneg Q) (by decide)
        hhC _).trans (hCorr.trans (mul_le_mul_of_nonneg_left ?_ zero_le))
      refine add_le_add ?_ hD₁
      rw [mul_comm]
      exact mul_le_mul hV hD₀ zero_le zero_le
    have hStat := (hStatic i (i+1) (by simp) (by simp) s).2
    have hStat' := hStat.trans (mul_le_mul_of_nonneg_left
      (show _ ≤ Δ by rw [hΔeq]; exact add_le_add (le_add_of_nonneg_right zero_le) le_rfl) zero_le)
    have heq' : raw (i+1) s-raw i s = X+(J₀-J i s)+(H (i+1) s-H i s) := by
      rw [hRaw,hRaw,← heq]
      abel
    rw [heq']
    refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add (tensorNorm_add_le _ _ _ _) le_rfl).trans
      ((add_le_add (add_le_add hPred' hCorr') hStat').trans ?_))
    rw [add_assoc,add_assoc,← add_mul,← add_mul,
      ← ENNReal.ofReal_add (by positivity : 0 ≤ A*(2*U+1)) hD.le,
      ← ENNReal.ofReal_add hB.le (by positivity)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by
        dsimp [C]
        linarith [mul_nonneg hB.le hU.le, mul_nonneg hA.le hU.le])) zero_le)

end SigmaModel.DriftMapOneStepBounds
