module

public import SigmaModel.Proofs.Drift.OneStep.SecondHessianData
public import SigmaModel.Proofs.Drift.OneStep.SchurFirstDifference
public import SigmaModel.Proofs.Drift.OneStep.ScalarRecursionDifference
import SigmaModel.Proofs.Drift.OneStep.ScalarRecursionEstimate
import SigmaModel.Proofs.Drift.OneStep.OrderZero
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# The second Hessian one-step bounds

L2406–L2408 and L2412–L2420. The sharp second scalar direction
is combined with the affine-normalized lower-order residual.
Consecutive differences use only the first five input components.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep

theorem second_hessian_bounds (hSchur : DriftSchurBounds.Stmt)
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
            (∀ k < (5 : Fin 6), N i k ≤ ENNReal.ofReal U ∧ N (i+1) k ≤ ENNReal.ofReal U) →
            N (i+1) 5 ≤ ENNReal.ofReal (1/4)*N i 5+ENNReal.ofReal C ∧
              (N i 5 ≤ ENNReal.ofReal U →
                δ (i+1) 5 ≤ ENNReal.ofReal (1/4)*δ i 5+
                  ENNReal.ofReal C*∑ k ∈ Finset.univ.filter (· < (5:Fin 6)),δ i k) := by
  obtain ⟨h₁,hh₁,data⟩ := second_hessian_data hSchur hReg hFold d hd φ hφ F
  obtain ⟨h₂,hh₂,changeSchur⟩ := schur_first_direction_difference hSchur φ hφ F
  obtain ⟨c,h₃,hc,hh₃,residue⟩ := second_residual_bounds hReg d hd φ hφ F
  obtain ⟨h₄,hh₄,lead⟩ := leading_hessian_bounds hSchur φ hφ F
  refine ⟨min (c/4) (min h₁ (min h₂ (min h₃ h₄))),lt_min (by positivity)
    (lt_min hh₁ (lt_min hh₂ (lt_min hh₃ hh₄))),fun h hh hr => ?_⟩
  have hhc : 2*h < c := by linarith [hr.trans (min_le_left _ _)]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁,data⟩ := data h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₂,changeSchur⟩ := changeSchur h hh (hr''.trans (min_le_left _ _))
  have hr''' := hr''.trans (min_le_right _ _)
  obtain ⟨L₃,residue⟩ := residue h hh (hr'''.trans (min_le_left _ _))
  obtain ⟨L₄,lead⟩ := lead h hh (hr'''.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ (max L₃ L₄)),fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ (max L₃ L₄))).trans hL
  have hL'' := (le_max_right L₂ (max L₃ L₄)).trans hL'
  obtain ⟨B₀,hB₀,data⟩ := data L ((le_max_left _ _).trans hL) hDy U hU
  obtain ⟨A₁,hA₁,changeSchur⟩ := changeSchur L ((le_max_left _ _).trans hL') U hU
  obtain ⟨A₂,hA₂,residue⟩ := residue L ((le_max_left _ _).trans hL'') U hU
  obtain ⟨C₁,hC₁,upper⟩ := scalar_recursion_upper hh
  obtain ⟨C₂,hC₂,difference⟩ := scalar_recursion_difference hh
  let B := max B₀ F.upper
  let A := A₁+A₂*DriftHighPrediction.latticeExpSum (c-2*h)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  have hA' : 0 ≤ A₂*DriftHighPrediction.latticeExpSum (c-2*h) :=
    mul_nonneg hA₂.le (tsum_nonneg fun _ => Real.exp_nonneg _)
  have hA : 0 < A := add_pos_of_pos_of_nonneg hA₁ hA'
  let C := max (B+C₁*B^2) (A+(1+C₂*B)*A+C₂*B)
  refine ⟨C,(by positivity : 0 < B+C₁*B^2).trans_le (le_max_left _ _),?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i N δ hPrev
  let r := fun x y : Lattice => euclNorm (y-x)
  have hrow := trajectory_leading_row hTraj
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
  have hF₁ (j : ℕ) (hj : j ∈ [i,i+1]) :
      driftTensorNorm r h ((T j).F 1) ≤ ENNReal.ofReal U := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · simpa [N,driftJetPartDistance,r] using (hPrev 4 (by decide)).1
    · simpa [N,driftJetPartDistance,r] using (hPrev 4 (by decide)).2
  obtain ⟨D,Z,hDL,hDS,hDE,hDA,hDN,hZL,hZS,hZE,hZN,hζ,hEq⟩ :=
    data κ a T M α ζ hForm hTraj hLoc i (hF₀ i (by simp)) (hG₀ i (by simp))
      (hK₁ i (by simp)) (hF₁ i (by simp))
  obtain ⟨D',Z',hDL',hDS',hDE',hDA',hDN',hZL',hZS',hZE',hZN',hζ',hEq'⟩ :=
    data κ a T M α ζ hForm hTraj hLoc (i+1) (hF₀ (i+1) (by simp)) (hG₀ (i+1) (by simp))
      (hK₁ (i+1) (by simp)) (hF₁ (i+1) (by simp))
  let v := (T i).K 2 0
  let w := (T (i+1)).K 2 0
  let w' := (T (i+2)).K 2 0
  let q := (T (i+1)).K 0 0
  let q' := (T (i+2)).K 0 0
  have hs (f) (hf : f ∈ [D,D',Z,Z',q,q',w,w']) :
      Summable (fun x => |f x| * Real.exp (h*latticeSize x)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDS
    · exact hDS'
    · exact hZS
    · exact hZS'
    · exact (localized_row_data (hLoc (i+1)) 0).1
    · exact (localized_row_data (hLoc (i+2)) 0).1
    · exact (localized_row_data (hLoc (i+1)) 2).1
    · exact (localized_row_data (hLoc (i+2)) 2).1
  have he (f) (hf : f ∈ [D,D',Z,Z',q,q',w,w']) : ∀ x, f (-x) = f x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hDE
    · exact hDE'
    · exact hZE
    · exact hZE'
    · exact even_of_turn fun x => ((localized_row_data (hLoc (i+1)) 0).2.2 x).1
    · exact even_of_turn fun x => ((localized_row_data (hLoc (i+2)) 0).2.2 x).1
    · exact even_of_turn fun x => ((localized_row_data (hLoc (i+1)) 2).2.2 x).1
    · exact even_of_turn fun x => ((localized_row_data (hLoc (i+2)) 2).2.2 x).1
  have hqN : driftStripNorm q h ≤ ENNReal.ofReal B := by
    have hLead := (lead L ((le_max_right _ _).trans hL'') κ C₀ a T M α ζ hForm hFree hTraj hLoc i).1
    exact (show driftStripNorm q h ≤ ENNReal.ofReal F.upper by
      simpa [q,driftJetPartDistance] using hLead).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hqN' : driftStripNorm q' h ≤ ENNReal.ofReal B := by
    have hLead := (lead L ((le_max_right _ _).trans hL'') κ C₀ a T M α ζ
      hForm hFree hTraj hLoc (i+1)).1
    exact (show driftStripNorm q' h ≤ ENNReal.ofReal F.upper by
      simpa [q',driftJetPartDistance] using hLead).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hZN' : driftStripNorm Z h ≤ ENNReal.ofReal B :=
    hZN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  constructor
  · have h := upper D Z q w B (driftStripNorm v h) hB
      (fun f hf => hs f (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; tauto))
      (fun f hf => he f (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; tauto))
      hDN hZN' hqN hEq
    simpa [N,driftJetPartDistance,v,w,C] using h.trans
      (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (le_max_left _ _ : B+C₁*B^2 ≤ C)))
  · intro hvN
    let Δ := ∑ k ∈ Finset.univ.filter (· < (5:Fin 6)),δ i k
    have hAj (j : ℕ) : driftAffine ((T j).K 0 0) = 1 := (hTraj j).2.2.1
    have hAff : driftAffine ((T (i+1)).K 0 0) = driftAffine ((T i).K 0 0) := by
      rw [hAj,hAj]
    let V := localized_series_direction (T i) (hLoc i) 1 (hTraj i).2.2.2.1
      ((T i).F 1) ((hLoc i).2.1 1)
    let V' := localized_series_direction (T (i+1)) (hLoc (i+1)) 1 (hTraj (i+1)).2.2.2.1
      ((T (i+1)).F 1) ((hLoc (i+1)).2.1 1)
    let E := leading_displacement hh (T i) (T (i+1)) (hLoc i) (hLoc (i+1)) hAff
    let W := V'.sub hh V
    have hΔeq : Δ = E.norm+W.norm := by
      have hfilter : Finset.univ.filter (· < (5:Fin 6)) = {0,1,2,3,4} := by decide
      rw [show Δ = ∑ k ∈ Finset.univ.filter (· < (5:Fin 6)),δ i k from rfl,hfilter]
      simp [δ,driftJetPartDistance,E,W,V,V',leading_displacement,
        localized_series_direction,LocalizedCorrectionDirection.sub,
        LocalizedCorrectionDirection.norm]
      abel
    have hΔ : Δ ≠ ∞ := by
      rw [hΔeq]
      exact ENNReal.add_ne_top.mpr ⟨E.norm_finite hh,W.norm_finite hh⟩
    have hδK : driftStripNorm (κ (i+1)-κ i) h ≤ Δ := by
      rw [show driftStripNorm (κ (i+1)-κ i) h = δ i 0 by simp [δ,driftJetPartDistance,hrow]]
      exact Finset.single_le_sum (fun _ _ => zero_le) (by decide)
    have hBase (X) (hX : X ∈ [T i,T (i+1)]) : driftTensorNorm r h (X.F 0) ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h X.G ≤ ENNReal.ofReal U ∧ driftStripNorm (X.K 1 0) h ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h (X.F 1) ≤ ENNReal.ofReal U := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
      rcases hX with rfl | rfl <;> exact ⟨hF₀ _ (by simp),hG₀ _ (by simp),
        hK₁ _ (by simp),hF₁ _ (by simp)⟩
    have hRδ (x : Lattice) : |(Z'-Z) x| ≤ A₂*Δ.toReal*Real.exp (-c*euclNorm x) := by
      refine le_of_tendsto ((hZL' x).sub (hZL x)).abs ?_
      filter_upwards [square_dist_eventually_eq (0:Lattice) x] with s hs
      have h := (residue (T i) (T (i+1)) (hLoc i) (hLoc (i+1)) hAff
        (hTraj i).2.2.2.1 (hTraj (i+1)).2.2.2.1
        (by rw [hrow]; exact hForm i) (by rw [hrow]; exact hForm (i+1)) hBase
        s ((squarePeriods s).proj x)).2
      simp only [map_zero,sub_zero] at hs
      rw [hΔeq,← hs]
      exact h
    have hRd := stripNorm_of_decay hh hhc (mul_nonneg hA₂.le ENNReal.toReal_nonneg) hRδ
    have hRd' : driftStripNorm (Z'-Z) h ≤ ENNReal.ofReal (A*Δ.toReal) := by
      refine hRd.trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp [A]
      nlinarith [mul_nonneg hA₁.le (ENNReal.toReal_nonneg (a := Δ))]
    have hv := localized_row_data (hLoc i) 2
    have hw := localized_row_data (hLoc (i+1)) 2
    have hS (f) (hf : f ∈ [v,w,D,D']) :
        Summable (fun x => |f x| * Real.exp (h*latticeSize x)) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact hv.1
      · exact hw.1
      · exact hDS
      · exact hDS'
    have hmass (f) (hf : f ∈ [v,w]) : ∑' x,f x = 0 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · exact hv.2.1
      · exact hw.2.1
    have hSym (f) (hf : f ∈ [v,w]) : ∀ x,
        f (quarterTurn x) = f x ∧ f (swapAxes x) = f x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl
      · exact hv.2.2
      · exact hw.2.2
    have hAff' : driftAffine (κ i) = driftAffine (κ (i+1)) := by
      rw [← hrow i,← hrow (i+1),hAj,hAj]
    have hDδ := changeSchur (κ i) (κ (i+1)) v w D D'
      (leading_isDriftScalar le_rfl (hForm i) (hTraj i).2.1 (hLoc i))
      (leading_isDriftScalar le_rfl (hForm (i+1)) (hTraj (i+1)).2.1 (hLoc (i+1)))
      (hForm i) (hForm (i+1)) hAff' hS hmass hSym
      (hTraj i).2.2.2.2.1 (hTraj (i+1)).2.2.2.2.1
      (fun f hf => he f (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hf ⊢; tauto))
      (by simpa [N,driftJetPartDistance,v] using hvN) hDL hDL'
    have hDδ' : driftStripNorm (D'-D) h ≤
        ENNReal.ofReal (1/4)*driftStripNorm (w-v) h+ENNReal.ofReal (A*Δ.toReal) := by
      refine hDδ.trans (add_le_add le_rfl ?_)
      rw [ENNReal.ofReal_mul hA.le,ENNReal.ofReal_toReal hΔ]
      exact mul_le_mul (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hA')) hδK zero_le zero_le
    have hqd : driftStripNorm (q'-q) h ≤ ENNReal.ofReal Δ.toReal := by
      rw [ENNReal.ofReal_toReal hΔ]
      have hLead := (lead L ((le_max_right _ _).trans hL'') κ C₀ a T M α ζ
        hForm hFree hTraj hLoc i).2
      refine (show driftStripNorm (q'-q) h ≤ ENNReal.ofReal (1/4)*
          driftStripNorm (κ (i+1)-κ i) h by
        simpa [q,q',driftJetPartDistance,hrow] using hLead).trans ?_
      exact (mul_le_of_le_one_left zero_le (by norm_num)).trans hδK
    have h := difference D D' Z Z' q q' w w' B A Δ.toReal (driftStripNorm (w-v) h)
      hB hA.le ENNReal.toReal_nonneg hs he hDδ' hZN' hqN' hqd hRd' hEq hEq'
    have hC' : A+(1+C₂*B)*A+C₂*B ≤ C := le_max_right _ _
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hΔ] at h
    exact (show δ (i+1) 5 ≤ ENNReal.ofReal (1/4)*δ i 5+
        ENNReal.ofReal (A+(1+C₂*B)*A+C₂*B)*Δ by
      simpa [δ,driftJetPartDistance,v,w,w'] using h).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC') zero_le))

end SigmaModel.DriftMapOneStepBounds

