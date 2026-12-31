module

public import SigmaModel.Proofs.Drift.OneStep.QuarticRegularity
import SigmaModel.Proofs.Drift.OneStep.Symmetry
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.OneStep.JetInputs
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.OneStep.QuarticUpper
import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Consecutive leading quartics

L2418–L2420. The difference at a common prediction gives the diagonal
contraction. The variation of the prediction and the observation and
area correction is charged to the difference of the scalar inputs.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard

/-- Comparing the leading quartics charges only the leading scalar difference. -/
theorem leading_quartic_difference (hReg : DriftMapRegularity.Stmt)
    (hHigh : DriftHighPrediction.Stmt) (d : ℕ) (hd : 2 ≤ d)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ → Lattice → ℝ) (C₀ : ℕ → Lattice → Lattice → ℝ)
        (a : ℕ → PolyCoef) (T : ℕ → DriftSeries d Lattice)
        (M : ℕ → ℝ → DriftTensors d Lattice) (α ζ : ℕ → ℝ),
        (∀ i, IsForm F (κ i)) → IsFreeTower (fun _ => ordinaryGrid φ L) κ C₀ →
        IsDriftMapTrajectory φ L κ a T M α ζ → (∀ i, IsDriftJetLocal h (T i)) →
        ∀ i,
          let r := fun x y => euclNorm (y - x)
          driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T (i + 2)).F 0 - (T (i + 1)).F 0) ≤
            ENNReal.ofReal (1 / 4) * driftTensorNorm r h ((T (i + 1)).F 0 - (T i).F 0) +
              ENNReal.ofReal C * driftStripNorm (κ (i + 1) - κ i) h := by
  obtain ⟨c, hR₀, hc, hRpos, hR⟩ := square_quartic_kernel_difference hReg d hd φ hφ F
  obtain ⟨hH₀, hHpos, hH⟩ := folded_prediction_diagonal hHigh d hd φ hφ F
  obtain ⟨G, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨min hH₀ (min c hR₀), lt_min hHpos (lt_min hc hRpos), ?_⟩
  intro h hh hrate
  have hhR := hrate.trans (min_le_right _ _)
  have hhc : h ≤ c := hhR.trans (min_le_left _ _)
  obtain ⟨εR, _, LR, hR⟩ := hR h hh (hhR.trans (min_le_right _ _))
  obtain ⟨εH, _, LH, hH⟩ := hH h hh (hrate.trans (min_le_left _ _))
  refine ⟨max Lg (max LR LH), ?_⟩
  intro L _ hL U hU
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LR LH)).trans hL
  obtain ⟨B, hB, high⟩ := hH L ((le_max_right _ _).trans hL')
  obtain ⟨R, hRp, reg⟩ := hR L ((le_max_left _ _).trans hL') U hU
  refine ⟨B + R, add_pos hB hRp, ?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i r hBound
  let k := κ i
  let k' := κ (i + 1)
  let f := (T i).F 0
  let f' := (T (i + 1)).F 0
  let g := ordinaryGrid φ L
  let A := quarticInput (k' - k) (f' - f)
  let N := driftTensorNorm r h (f' - f)
  let Δ := driftStripNorm (k' - k) h
  let E := ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal (B + R) * Δ
  change _ ≤ E
  have hLocF := (hLoc i).2.1 0
  have hLocF' := (hLoc (i + 1)).2.1 0
  have hεR (j : ℕ) : IsDriftScalar F (h / 2) εR (κ j) :=
    leading_isDriftScalar (by linarith) (hForm j) (hTraj j).2.1 (hLoc j)
  have hεH : IsDriftScalar F (h / 4) εH k' :=
    leading_isDriftScalar (by linarith) (hForm (i + 1)) (hTraj (i + 1)).2.1 (hLoc (i + 1))
  have hScalar (j : ℕ) :
      Summable (fun x => |κ j x| * Real.exp (h * FreeStep.latticeSize x)) ∧
        ∀ x, κ j (-x) = κ j x := by
    obtain ⟨k₁, hk₁, hs, _, hsym⟩ := (hLoc j).1 0
    have he : k₁ = κ j := by
      funext z
      simpa only [convKer, sub_zero] using
        congrFun (congrFun (hk₁.symm.trans (hTraj j).2.1) 0) z
    exact ⟨he ▸ hs, he ▸ FreeStep.even_of_turn (fun x => (hsym x).1)⟩
  let S (s : ℕ) := squareQuartic φ L s k' f' - squareQuartic φ L s k f
  have hlim (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) :
      Tendsto (fun s => S s ((squarePeriods s).proj ∘ I) w) atTop
        (𝓝 (((T (i + 2)).F 0 - (T (i + 1)).F 0) I w)) :=
    (leading_quartic_limit hTraj (i + 1) I w).sub (leading_quartic_limit hTraj i I w)
  refine plane_tensor_bound_of_square_limit_ennreal S hlim fun s => ?_
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  have hPV : Periods.IsCoarse g P V := ObsFold.square_coarse φ L (s + 3)
  have hs : 3 ≤ L * (s + 3) :=
    (by omega : 3 ≤ s + 3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
  have hW (j : ℕ) :
      HasDriftWardAt ((quarticInput (κ j) ((T j).F 0)).fold P) 3 := by
    let A' : DriftTensors d Lattice := ⟨(T j).K 0, (T j).F 0, (T j).G⟩
    have hK : ((quarticInput (κ j) ((T j).F 0)).fold P).K = (A'.fold P).K := by
      simp [quarticInput, A', DriftTensors.fold, (hTraj j).2.1]
    exact (quartic_ward_congr hK
      (show ((quarticInput (κ j) ((T j).F 0)).fold P).F = (A'.fold P).F from rfl)).mpr
      (trajectory_square_ward hd hs hh hTraj hForm hLoc j).1.1
  have hWard : HasDriftWardAt (A.fold P) 3 :=
    folded_difference_ward P hh hLocF' hLocF (hScalar (i + 1)).1 (hScalar i).1
      (hW (i + 1)) (hW i)
  have hSym (j : ℕ) (I : Fin 4 → Site (L * (s + 3)) (L * (s + 3)))
      (w : Fin 4 → Amb d) (p : Equiv.Perm (Fin 4)) :
      driftFoldTensor P ((T j).F 0) (I ∘ p) (w ∘ p) = driftFoldTensor P ((T j).F 0) I w := by
    obtain ⟨_, _, _, _, _, _, _, ⟨σ, U', hCoef⟩, _⟩ := hTraj j
    exact (folded_higher_input_symmetry hh hCoef (hLoc j) (hTraj j).1 hs).1 0 I w p
  have hSym' (I : Fin 4 → Site (L * (s + 3)) (L * (s + 3))) (w : Fin 4 → Amb d)
      (p : Equiv.Perm (Fin 4)) :
      driftFoldTensor P (f' - f) (I ∘ p) (w ∘ p) = driftFoldTensor P (f' - f) I w := by
    rw [foldTensor_sub P hh hLocF' hLocF]
    exact congrArg₂ (· - ·) (hSym (i + 1) I w p) (hSym i I w p)
  have hPred := high k' (k' - k) (C₀ (i + 1)) A 4 (.inl rfl) hεH (hFree.cov (i + 1))
    rfl (DriftSchur.weighted_sub (hScalar (i + 1)).1 (hScalar i).1)
    (fun x => congrArg₂ (· - ·) ((hScalar (i + 1)).2 x) ((hScalar i).2 x))
    (tensor_sub_local hLocF' hLocF) (zero_tensor_local d 6 h) P V hPV hWard hSym'
  have hReg := reg k k' f (hεR i) (hεR (i + 1)) (hScalar i).1 (hScalar (i + 1)).1
    (hScalar i).2 (hScalar (i + 1)).2 hLocF hBound s
  have hDiag := folded_quartic_sub hg (hForm (i + 1)) (hFree.cov (i + 1)) P V hPV
    hh hLocF' hLocF hSym'
  let D := driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ (i + 1))))
    ((A.fold P).entry 4)
  have hD : squareQuartic φ L s k' f' - squareQuartic φ L s k' f = D := by
    simpa only [squareQuartic, D, P, V, g, A, DriftTensors.entry, DriftTensors.fold, quarticInput]
      using hDiag
  have hS : S s = D + (squareQuartic φ L s k' f - squareQuartic φ L s k f) := by
    rw [← hD]
    dsimp only [S]
    abel
  have hPred' : driftTensorNorm V.dist h D ≤ ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal B * Δ := by
    simpa [D, N, Δ, A, quarticInput, DriftTensors.entry] using hPred
  have hReg' : driftTensorNorm V.dist h
      (squareQuartic φ L s k' f - squareQuartic φ L s k f) ≤ ENNReal.ofReal R * Δ :=
    (tensorNorm_rate_mono V.dist (DriftHighPrediction.dist_nonneg V) (by decide) hhc _).trans hReg
  rw [hS, show E = ENNReal.ofReal (1 / 4) * N + ENNReal.ofReal (B + R) * Δ from rfl,
    ENNReal.ofReal_add hB.le hRp.le, add_mul, ← add_assoc]
  exact (tensorNorm_add_le _ _ _ _).trans (add_le_add hPred' hReg')

end SigmaModel.DriftMapOneStepBounds
