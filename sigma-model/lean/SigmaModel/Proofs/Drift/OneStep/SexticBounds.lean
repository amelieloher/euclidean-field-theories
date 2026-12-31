module

public import SigmaModel.Proofs.Drift.OneStep.SexticWard
public import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
public import SigmaModel.Proofs.Drift.OneStep.QuarticUpper
import SigmaModel.Proofs.Drift.OneStep.Symmetry
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.OneStep.Ward
import SigmaModel.Proofs.Drift.OneStep.JetInputs
import SigmaModel.Proofs.Obs.Grid.GridInstances
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.FreeStep.Symbol

/-!
# One-step estimates for the leading sextic

L2392–L2396 and L2410–L2420. The fixed-covariance comparison holds with
the quartic fixed. The variation of the quartic and Hessian costs only
their input difference when the earlier sextic is bounded.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard FreeStep

/-- Both of the one-step bounds for the leading sextic. -/
theorem leading_sextic_bounds (hReg : DriftMapRegularity.Stmt)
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
          driftStripNorm (κ i) h ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T i).F 0) ≤ ENNReal.ofReal U →
          driftTensorNorm r h ((T (i + 1)).F 0) ≤ ENNReal.ofReal U →
          driftTensorNorm r h (T (i + 1)).G ≤
            ENNReal.ofReal (1 / 4) * driftTensorNorm r h (T i).G + ENNReal.ofReal C ∧
          (driftTensorNorm r h (T i).G ≤ ENNReal.ofReal U →
            driftTensorNorm r h ((T (i + 2)).G - (T (i + 1)).G) ≤
              ENNReal.ofReal (1 / 4) * driftTensorNorm r h ((T (i + 1)).G - (T i).G) +
              ENNReal.ofReal C * (driftStripNorm (κ (i + 1) - κ i) h +
                driftTensorNorm r h ((T (i + 1)).F 0 - (T i).F 0))) := by
  obtain ⟨hR₀, hRp, hR⟩ := square_corrections_bounds hReg d hd φ hφ F
  obtain ⟨hH₀, hHp, hH⟩ := folded_prediction_diagonal hHigh d hd φ hφ F
  obtain ⟨G, Lg, hGrid⟩ := GridInstances.proof φ hφ
  refine ⟨min hH₀ hR₀, lt_min hHp hRp, fun h hh hr => ?_⟩
  obtain ⟨εR, _, LR, hR⟩ := hR h hh (hr.trans (min_le_right _ _))
  obtain ⟨εH, _, LH, hH⟩ := hH h hh (hr.trans (min_le_left _ _))
  refine ⟨max Lg (max LR LH), fun L _ hL U hU => ?_⟩
  have hg := (hGrid L ((le_max_left _ _).trans hL)).1
  have hL' := (le_max_right Lg (max LR LH)).trans hL
  obtain ⟨B, hB, high⟩ := hH L ((le_max_right _ _).trans hL')
  obtain ⟨R, hR, reg⟩ := hR L ((le_max_left _ _).trans hL') U hU
  let C := B * (U + U) + B + R
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro κ C₀ a T M α ζ hForm hFree hTraj hLoc i r hkN hfN hfN'
  let g := ordinaryGrid φ L
  let K (j : ℕ) := κ j
  let Q (j : ℕ) := (T j).F 0
  let H (j : ℕ) := (T j).G
  let A (j : ℕ) := sexticInput (K j) (Q j) (H j)
  have hkR (j : ℕ) : IsDriftScalar F (h / 2) εR (K j) :=
    leading_isDriftScalar (by linarith) (hForm j) (hTraj j).2.1 (hLoc j)
  have hkH (j : ℕ) : IsDriftScalar F (h / 4) εH (K j) :=
    leading_isDriftScalar (by linarith) (hForm j) (hTraj j).2.1 (hLoc j)
  have hk (j : ℕ) : IsDriftScalar F h 0 (K j) :=
    leading_isDriftScalar le_rfl (hForm j) (hTraj j).2.1 (hLoc j)
  have he (j : ℕ) : ∀ x, K j (-x) = K j x :=
    even_of_turn fun x => ((hk j).2.2.1 x).1
  have hq (j : ℕ) : IsDriftTensor h (Q j) := (hLoc j).2.1 0
  have hH (j : ℕ) : IsDriftTensor h (H j) := (hLoc j).2.2
  have hWard (j s : ℕ) :
      HasDriftWardAt ((A j).fold (Periods.square (L * (s + 3)) (L * (s + 3)))) 5 := by
    have hs : 3 ≤ L * (s + 3) :=
      (by omega : 3 ≤ s + 3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
    have hw := (trajectory_square_ward hd hs hh hTraj hForm hLoc j).1.2
    simpa only [A, K, Q, H, sexticInput, ← (hTraj j).2.1] using hw
  have hSym (j s : ℕ) (I : Fin 6 → Site (L * (s + 3)) (L * (s + 3)))
      (w : Fin 6 → Amb d) (p : Equiv.Perm (Fin 6)) :
      let P := Periods.square (L * (s + 3)) (L * (s + 3))
      driftFoldTensor P (H j) (I ∘ p) (w ∘ p) = driftFoldTensor P (H j) I w := by
    have hs : 3 ≤ L * (s + 3) :=
      (by omega : 3 ≤ s + 3).trans (Nat.le_mul_of_pos_left _ (NeZero.pos L))
    obtain ⟨_, _, _, _, _, _, _, ⟨σ, U', hCoef⟩, _⟩ := hTraj j
    exact (folded_higher_input_symmetry hh hCoef (hLoc j) (hTraj j).1 hs).2 I w p
  constructor
  · refine plane_tensor_bound_of_square_limit_ennreal
      (fun s => squareSextic φ L s (K i) (Q i) (H i)) (leading_sextic_limit hTraj i) fun s => ?_
    let P := Periods.square (L * (s + 3)) (L * (s + 3))
    let V := squarePeriods s
    have hPV : P.IsCoarse g V := ObsFold.square_coarse φ L (s + 3)
    let Z := sexticInput (K i) (Q i) 0
    have hz : IsDriftTensor h (0 : DriftTensor d Lattice 6) := zero_tensor_local d 6 h
    have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
        IsDriftTensor h (Z.entry m) ∧ IsDriftTensor h (Z.entry m) ∧
        driftTensorNorm r h (Z.entry m) ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h (Z.entry m) ≤ ENNReal.ofReal U := by
      rcases hm with rfl | rfl
      · exact ⟨hq i, hq i, hfN, hfN⟩
      · exact ⟨hz, hz, by simp [Z, sexticInput, DriftTensors.entry],
          by simp [Z, sexticInput, DriftTensors.entry]⟩
    have hBase := (reg (K i) (K i) Z Z (hkR i) (hkR i) rfl rfl (hk i).1 (hk i).1
      6 (.inr (.inr rfl)) hIn s 1).1
    have hPred := high (K i) (K i) (C₀ i) (A i) 6 (.inr rfl) (hkH i) (hFree.cov i)
      rfl (hk i).1 (he i) (hq i) (hH i) P V hPV (hWard i s) (hSym i s)
    have hDiag := folded_sextic_sub hg (hForm i) (hFree.cov i) P V hPV hh (hq i) (hH i) hz
      (by simpa using hSym i s)
    let D := driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ i)))
      (((A i).fold P).entry 6)
    have hEq : squareSextic φ L s (K i) (Q i) (H i) =
        D + squareCorrections φ L s Z 6 1 := by
      apply sub_eq_iff_eq_add.mp
      simpa [squareSextic, squareCorrections, D, P, V, g, A, Z, sexticInput, squarePeriods,
        DriftTensors.entry, DriftTensors.fold] using hDiag
    rw [hEq]
    refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add hPred hBase).trans ?_)
    simp only [A, sexticInput, DriftTensors.entry, ite_true]
    rw [add_assoc]
    have hsum := add_le_add hkN hfN
    rw [← ENNReal.ofReal_add hU.le hU.le] at hsum
    refine add_le_add le_rfl (?_ : _ ≤ ENNReal.ofReal C)
    refine (ENNReal.ofReal_le_ofReal (show B * (U + U) + R ≤ C by dsimp [C]; linarith)).trans' ?_
    rw [ENNReal.ofReal_add (by positivity) hR.le, ENNReal.ofReal_mul hB.le]
    exact add_le_add (mul_le_mul_of_nonneg_left hsum zero_le) le_rfl
  · intro hGN
    let S (s : ℕ) := squareSextic φ L s (K (i + 1)) (Q (i + 1)) (H (i + 1)) -
      squareSextic φ L s (K i) (Q i) (H i)
    have hlim (I : Fin 6 → Lattice) (w : Fin 6 → Amb d) :
        Tendsto (fun s => S s ((squarePeriods s).proj ∘ I) w) atTop
          (𝓝 ((H (i + 2) - H (i + 1)) I w)) :=
      (leading_sextic_limit hTraj (i + 1) I w).sub (leading_sextic_limit hTraj i I w)
    refine plane_tensor_bound_of_square_limit_ennreal S hlim fun s => ?_
    let P := Periods.square (L * (s + 3)) (L * (s + 3))
    let V := squarePeriods s
    have hPV : P.IsCoarse g V := ObsFold.square_coarse φ L (s + 3)
    let AΔ := sexticInput (K (i + 1) - K i) (Q (i + 1) - Q i) (H (i + 1) - H i)
    let Z := sexticInput (K (i + 1)) (Q (i + 1)) (H i)
    have hIn (m : ℕ) (hm : m = 4 ∨ m = 6) :
        IsDriftTensor h ((A i).entry m) ∧ IsDriftTensor h (Z.entry m) ∧
        driftTensorNorm r h ((A i).entry m) ≤ ENNReal.ofReal U ∧
        driftTensorNorm r h (Z.entry m) ≤ ENNReal.ofReal U := by
      rcases hm with rfl | rfl
      · exact ⟨hq i, hq (i + 1), hfN, hfN'⟩
      · exact ⟨hH i, hH i, hGN, hGN⟩
    have hVariation := (reg (K i) (K (i + 1)) (A i) Z (hkR i) (hkR (i + 1)) rfl rfl
      (hk i).1 (hk (i + 1)).1 6 (.inr (.inr rfl)) hIn s 1).2
    have hW := folded_sextic_difference_ward P hh (hk (i + 1)).1 (hk i).1
      (hq (i + 1)) (hq i) (hH (i + 1)) (hH i) (hWard (i + 1) s) (hWard i s)
    have hSymΔ (I : Fin 6 → Site (L * (s + 3)) (L * (s + 3))) (w : Fin 6 → Amb d)
        (p : Equiv.Perm (Fin 6)) :
        driftFoldTensor P (H (i + 1) - H i) (I ∘ p) (w ∘ p) =
          driftFoldTensor P (H (i + 1) - H i) I w := by
      rw [foldTensor_sub P hh (hH (i + 1)) (hH i)]
      exact congrArg₂ (· - ·) (hSym (i + 1) s I w p) (hSym i s I w p)
    have hPred := high (K (i + 1)) (K (i + 1) - K i) (C₀ (i + 1)) AΔ 6 (.inr rfl)
      (hkH (i + 1)) (hFree.cov (i + 1)) rfl (DriftSchur.weighted_sub (hk (i + 1)).1 (hk i).1)
      (fun x => congrArg₂ (· - ·) (he (i + 1) x) (he i x))
      (tensor_sub_local (hq (i + 1)) (hq i)) (tensor_sub_local (hH (i + 1)) (hH i))
      P V hPV hW hSymΔ
    have hDiag := folded_sextic_sub hg (hForm (i + 1)) (hFree.cov (i + 1)) P V hPV hh
      (hq (i + 1)) (hH (i + 1)) (hH i) hSymΔ
    let D := driftTensorPrediction (foldKernel P.lift V.proj (g.pred (C₀ (i + 1))))
      ((AΔ.fold P).entry 6)
    have hD : squareSextic φ L s (K (i + 1)) (Q (i + 1)) (H (i + 1)) -
        squareCorrections φ L s Z 6 1 = D := by
      simpa [squareSextic, squareCorrections, D, P, V, g, AΔ, Z, sexticInput, squarePeriods,
        DriftTensors.entry, DriftTensors.fold] using hDiag
    have hEq : S s = D + (squareCorrections φ L s Z 6 1 - squareCorrections φ L s (A i) 6 1) := by
      rw [← hD]
      change _ = _ + (_ - squareSextic φ L s (K i) (Q i) (H i))
      dsimp only [S]
      abel
    rw [hEq]
    refine (tensorNorm_add_le _ _ _ _).trans ((add_le_add hPred hVariation).trans ?_)
    simp only [AΔ, A, Z, sexticInput, DriftTensors.entry, ite_true,
      sub_self, tensorNorm_zero, add_zero]
    rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hB.le hR.le]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (by
        dsimp [C]
        nlinarith only [mul_nonneg hB.le (add_nonneg hU.le hU.le)]))
      zero_le)

end SigmaModel.DriftMapOneStepBounds
