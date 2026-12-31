module

public import SigmaModel.Proofs.Drift.OneStep.QuarticOutput
public import SigmaModel.Proofs.Drift.OneStep.FoldDistance
public import SigmaModel.Statements.Drift.MapRegularity
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.OneStep.TensorNorm
import SigmaModel.Proofs.Drift.OneStep.JetInputs

/-!
# Variation of the leading fourth correction at fixed quartic

L2341–L2348 and L2418–L2420. The off-diagonal quartic difference is
estimated with the first correction's finite-quotient line bound.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

/-- The regularity estimate compares two scalar inputs while the quartic
is held fixed. -/
theorem square_quartic_kernel_difference (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ B : ℝ, 0 < B → ∃ D : ℝ, 0 < D ∧
        ∀ (κ κ' : Lattice → ℝ) (T : DriftTensor d Lattice 4),
          IsDriftScalar F (h / 2) ε κ → IsDriftScalar F (h / 2) ε κ' →
          Summable (fun x => |κ x| * Real.exp (h * FreeStep.latticeSize x)) →
          Summable (fun x => |κ' x| * Real.exp (h * FreeStep.latticeSize x)) →
          (∀ x, κ (-x) = κ x) → (∀ x, κ' (-x) = κ' x) →
          IsDriftTensor h T →
          driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B →
          ∀ s,
            driftTensorNorm (DriftWard.squarePeriods s).dist c
              (squareQuartic φ L s κ' T - squareQuartic φ L s κ T) ≤
                ENNReal.ofReal D * driftStripNorm (κ' - κ) h := by
  obtain ⟨c, hR, hc, hhR, _, reg⟩ := hReg φ hφ F d hd
  refine ⟨c, 2 * hR, hc, by positivity, fun h hh hSmall => ?_⟩
  obtain ⟨ε, hε, L₀, reg⟩ := reg (h / 2) (half_pos hh) (by linarith)
  refine ⟨ε, hε, L₀, fun L _ hL B hB => ?_⟩
  obtain ⟨R, hR, reg⟩ := reg L hL B hB
  have hfac : 0 ≤ inputFoldFactor h :=
    (foldFactor_nonneg 1 (h / 2)).trans (le_max_left _ _)
  refine ⟨R * (1 + inputFoldFactor h), by positivity, ?_⟩
  intro κ κ' T hκ hκ' hk hk' he he' hT hN s
  let A := quarticInput κ T
  let A' := quarticInput κ' T
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let U := DriftWard.squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P U
  let r := fun x y : Lattice => euclNorm (y - x)
  have hn₄ : driftTensorNorm r (h / 2) T ≤ driftTensorNorm r h T :=
    tensorNorm_rate_mono r (fun _ _ => Real.sqrt_nonneg _) (by decide) (by linarith) T
  have hhT : IsDriftTensor (h / 2) T := ⟨hn₄.trans_lt hT.1, hT.2⟩
  have hz : IsDriftTensor (h / 2) (0 : DriftTensor d Lattice 6) :=
    ⟨by simp, (fun _ => ⟨0, by simp⟩), by simp⟩
  have hInput (m : ℕ) (hm : m = 4 ∨ m = 6) :
      IsDriftTensor (h / 2) (A.entry m) ∧ IsDriftTensor (h / 2) (A'.entry m) ∧
        driftTensorNorm r (h / 2) (A.entry m) ≤ ENNReal.ofReal B ∧
        driftTensorNorm r (h / 2) (A'.entry m) ≤ ENNReal.ofReal B := by
    rcases hm with rfl | rfl
    · exact ⟨hhT, hhT, hn₄.trans hN, hn₄.trans hN⟩
    · exact ⟨hz, hz, by simp [A, quarticInput, DriftTensors.entry],
        by simp [A', quarticInput, DriftTensors.entry]⟩
  have hCoarse : P.IsCoarse (ordinaryGrid φ L) U := ObsFold.square_coarse φ L (s + 3)
  obtain ⟨_, hLine⟩ := reg κ κ' A A' hκ hκ' rfl rfl hInput 4 (.inr (.inl rfl))
  have hDiff := ((hLine P U hCoarse) 0).2.2
  have hA₀ : (A.fold P).mix (A'.fold P) 0 = A.fold P := by
    cases A.fold P
    simp [DriftTensors.mix]
  have hA₁ : (A.fold P).mix (A'.fold P) 1 = A'.fold P := by
    cases A'.fold P
    simp [DriftTensors.mix]
  simp only [hA₀, hA₁, ite_true] at hDiff
  rw [show h / 2 / 2 = h / 4 by ring] at hDiff
  have heq (m : ℕ) :
      (A.fold P).entry m - (A'.fold P).entry m =
        -((A'.fold P).entry m - (A.fold P).entry m) := by ring
  have hNormNeg (m : ℕ) (J J' : DriftTensor d (Site (L * (s + 3)) (L * (s + 3))) m)
      (hEq : J = -J') : driftTensorNorm P.dist (h / 4) J = driftTensorNorm P.dist (h / 4) J' := by
    rw [hEq]
    simp [driftTensorNorm, Pi.neg_apply]
  simp_rw [fun m => hNormNeg m _ _ (heq m)] at hDiff
  have hF₀ : IsDriftTensor h (0 : DriftTensor d Lattice 6) :=
    ⟨by simp, (fun _ => ⟨0, by simp⟩), by simp⟩
  have hDistance := folded_input_distance_le P hh (T := A') (T' := A) rfl rfl hk' hk he' he
    hT hT hF₀ hF₀
  have hDistance' : (∑ m ∈ ({2, 4, 6} : Finset ℕ),
        driftTensorNorm P.dist (h / 4) ((A'.fold P).entry m - (A.fold P).entry m)) ≤
        ENNReal.ofReal (inputFoldFactor h) * driftStripNorm (κ' - κ) h := by
    simpa [A, A', quarticInput] using hDistance
  change driftTensorNorm U.dist c
    ((driftFiniteCorrections Q (A'.fold P) 4).1 - (driftFiniteCorrections Q (A.fold P) 4).1) ≤ _
  refine hDiff.trans ((mul_le_mul_of_nonneg_left hDistance' zero_le).trans ?_)
  rw [← mul_assoc, ENNReal.ofReal_mul hR.le]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (by linarith : inputFoldFactor h ≤ 1 + inputFoldFactor h)) zero_le)
    zero_le

end SigmaModel.DriftMapOneStepBounds
