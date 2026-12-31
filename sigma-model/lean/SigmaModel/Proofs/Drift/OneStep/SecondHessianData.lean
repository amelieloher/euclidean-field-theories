module

public import SigmaModel.Proofs.Drift.OneStep.SecondResidualBounds
public import SigmaModel.Proofs.Drift.OneStep.TrajectoryJetBound
public import SigmaModel.Proofs.Drift.OneStep.SharpFirstDirection
import SigmaModel.Proofs.Drift.OneStep.ScalarRecursionEstimate
import SigmaModel.Proofs.Drift.OneStep.OrderZero
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Plane second Hessian coefficient and normalization

L2406–L2408. The sharp linear Schur direction has zero affine
moment. The residual is the plane limit of the lower-order
finite coefficients, so the affine moment identifies ζ.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep DriftMapRegularity

theorem second_hessian_data (hSchur : DriftSchurBounds.Stmt)
    (hReg : DriftMapRegularity.Stmt) (hFold : DriftMapFoldingJets.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
        ∀ (κ : ℕ → Lattice → ℝ) (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
          (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ)
          (_hForm : ∀ i, IsForm F (κ i)) (hTraj : IsDriftMapTrajectory φ L κ a T M α ζ)
          (hLoc : ∀ i, IsDriftJetLocal h (T i)) (i : ℕ),
          let r := fun x y => euclNorm (y-x)
          driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U →
          driftTensorNorm r h (T i).G ≤ ENNReal.ofReal U →
          driftStripNorm ((T i).K 1 0) h ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T i).F 1) ≤ ENNReal.ofReal U →
          ∃ D Z : Lattice → ℝ,
            (∀ x, Tendsto (fun s => squareSchurDirection φ L s (κ i) ((T i).K 2 0) 1
              ((squarePeriods s).proj x)) atTop (𝓝 (D x))) ∧
            Summable (fun x => |D x| * Real.exp (h*latticeSize x)) ∧
            (∀ x, D (-x) = D x) ∧ driftAffine D = 0 ∧
            driftStripNorm D h ≤ ENNReal.ofReal (1/4)*driftStripNorm ((T i).K 2 0) h ∧
            (∀ x, Tendsto (fun s => squareSecondResidual (L := L) (by omega : 0 < d) φ s (T i)
              (hLoc i) (hTraj i).2.2.2.1 ((squarePeriods s).proj x)) atTop (𝓝 (Z x))) ∧
            Summable (fun x => |Z x| * Real.exp (h*latticeSize x)) ∧
            (∀ x, Z (-x) = Z x) ∧ driftStripNorm Z h ≤ ENNReal.ofReal C ∧
            ζ i = driftAffine Z ∧
            (T (i+1)).K 2 0 = D+Z-driftAffine Z • (T (i+1)).K 0 0 := by
  obtain ⟨h₁,hh₁,sharp⟩ := sharp_first_direction hSchur φ hφ F
  obtain ⟨c,h₂,hc,hh₂,residue⟩ := second_residual_bounds hReg d hd φ hφ F
  obtain ⟨b,h₃,hb,hh₃,_,setup⟩ := scalar_parameters φ hφ F
  obtain ⟨h₄,hh₄,fold⟩ := trajectory_jet_bound hFold d hd φ hφ F
  refine ⟨min (c/4) (min h₁ (min h₂ (min h₃ h₄))),lt_min (by positivity)
    (lt_min hh₁ (lt_min hh₂ (lt_min hh₃ hh₄))),fun h hh hr => ?_⟩
  have hhc : 2*h < c := by linarith [hr.trans (min_le_left _ _)]
  have hr' := hr.trans (min_le_right _ _)
  obtain ⟨L₁,sharp⟩ := sharp h hh (hr'.trans (min_le_left _ _))
  have hr'' := hr'.trans (min_le_right _ _)
  obtain ⟨L₂,residue⟩ := residue h hh (hr''.trans (min_le_left _ _))
  have hr''' := hr''.trans (min_le_right _ _)
  obtain ⟨ε,R,hε,hR,L₃,setup⟩ := setup h hh (hr'''.trans (min_le_left _ _))
  obtain ⟨L₄,fold⟩ := fold h hh (hr'''.trans (min_le_right _ _))
  refine ⟨max L₁ (max L₂ (max L₃ L₄)),fun L _ hL hDy U hU => ?_⟩
  have hL' := (le_max_right L₁ (max L₂ (max L₃ L₄))).trans hL
  have hL'' := (le_max_right L₂ (max L₃ L₄)).trans hL'
  obtain ⟨B,hB,residue⟩ := residue L ((le_max_left _ _).trans hL') U hU
  obtain ⟨Ag,hg,setup⟩ := setup L ((le_max_left _ _).trans hL'')
  let C := B*DriftHighPrediction.latticeExpSum (c-2*h)
  have hC : 0 < C := mul_pos hB (DriftHighPrediction.latticeExpSum_pos (by linarith))
  refine ⟨C,hC,?_⟩
  intro κ a T M α ζ hForm hTraj hLoc i r hF hG hK₁ hF₁
  have hrow := trajectory_leading_row hTraj
  let v := (T i).K 2 0
  let q := (T (i+1)).K 0 0
  let w := (T (i+1)).K 2 0
  have hv := localized_row_data (hLoc i) 2
  obtain ⟨D,hDL,hDS,hDE,hDA,hDN⟩ := sharp L ((le_max_left _ _).trans hL)
    (κ i) v (leading_isDriftScalar le_rfl (hForm i) (hTraj i).2.1 (hLoc i))
    hv.1 hv.2.1 hv.2.2 (hTraj i).2.2.2.2.1
  let Z := w+ζ i • q-D
  have hClass : IsForm F ((T i).K 0 0) := by rw [hrow]; exact hForm i
  obtain ⟨E,c',hE,hc',hJet⟩ := fold L ((le_max_right _ _).trans hL'') hDy
    κ a T M α ζ hForm hTraj hLoc i
  have hZL := second_hessian_residual_limit (by omega : 0 < d) hg hh hε
    (div_pos hb (by exact_mod_cast NeZero.pos L)) (show 0 ≤ R*(L:ℝ)^2 by positivity)
    setup (T i) (T (i+1)) (hLoc i) (hLoc (i+1)) hClass
    (hTraj i).2.2.2.1 (hTraj i).2.2.2.2.1 (M i) hE.le hc'
    (hTraj i).2.2.2.2.2.2.1 hJet D (by simpa only [hrow] using hDL)
  have hZb (x : Lattice) : |Z x| ≤ B*Real.exp (-c*euclNorm x) := by
    refine le_of_tendsto (hZL x).abs ?_
    filter_upwards [square_dist_eventually_eq (0:Lattice) x] with s hs
    have h := (residue (T i) (T i) (hLoc i) (hLoc i) rfl
      (hTraj i).2.2.2.1 (hTraj i).2.2.2.1 hClass hClass
      (fun X hX => by
        have he : X = T i := by simpa using hX
        subst X
        exact ⟨hF,hG,hK₁,hF₁⟩) s ((squarePeriods s).proj x)).1
    simp only [map_zero,sub_zero] at hs
    rwa [hs] at h
  have hZS := scalar_weighted_of_decay hh.le hhc hB.le hZb
  have hZN := stripNorm_of_decay hh hhc hB.le hZb
  have hq := localized_row_data (hLoc (i+1)) 0
  have hw := localized_row_data (hLoc (i+1)) 2
  have hqE := even_of_turn fun x => (hq.2.2 x).1
  have hwE := even_of_turn fun x => (hw.2.2 x).1
  have hZE (x : Lattice) : Z (-x) = Z x := by
    change w (-x)+ζ i*q (-x)-D (-x) = w x+ζ i*q x-D x
    rw [show w (-x) = w x from hwE x,show q (-x) = q x from hqE x,hDE x]
  have hEq : w = D+Z-ζ i • q := by dsimp [Z]; abel
  have hs (f) (hf : f ∈ [D,Z,w,q]) :
      Summable (fun x => |f x| * Real.exp (h*latticeSize x)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hDS
    · exact hZS
    · exact hw.1
    · exact hq.1
  have he (f) (hf : f ∈ [D,Z,w,q]) : ∀ x, f (-x) = f x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hDE
    · exact hZE
    · exact hwE
    · exact hqE
  have hζ := affine_coefficient_identification hh hs he hDA
    (hTraj (i+1)).2.2.2.2.1 (hTraj (i+1)).2.2.1 hEq
  refine ⟨D,Z,hDL,hDS,hDE,hDA,hDN,hZL,hZS,hZE,hZN,hζ,?_⟩
  rw [← hζ]
  exact hEq

end SigmaModel.DriftMapOneStepBounds


