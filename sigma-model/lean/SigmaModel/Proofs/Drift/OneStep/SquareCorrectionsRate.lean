module

public import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Fixed output rate for square correction differences

L2341–L2348 and L2406–L2418. The output exponent is retained
for scalar strip estimates at a narrower input rate.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard

/-- Apply the finite line bound, with the distances on the original plane. -/
theorem square_corrections_bounds_at_rate (hReg : DriftMapRegularity.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ (κ κ' : Lattice → ℝ) (A A' : DriftTensors d Lattice),
          IsDriftScalar F (h / 2) ε κ → IsDriftScalar F (h / 2) ε κ' →
          A.K = convKer κ → A'.K = convKer κ' →
          Summable (fun x => |κ x| * Real.exp (h * latticeSize x)) →
          Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)) →
          ∀ (m : ℕ), m = 2 ∨ m = 4 ∨ m = 6 →
          let r := fun x y : Lattice => euclNorm (y - x)
          (∀ n, n = 4 ∨ n = 6 →
            IsDriftTensor h (A.entry n) ∧ IsDriftTensor h (A'.entry n) ∧
            driftTensorNorm r h (A.entry n) ≤ ENNReal.ofReal B ∧
            driftTensorNorm r h (A'.entry n) ≤ ENNReal.ofReal B) →
          ∀ s p, let V := squarePeriods s
            driftTensorNorm V.dist c (squareCorrections φ L s A m p) ≤ ENNReal.ofReal C ∧
            driftTensorNorm V.dist c
                (squareCorrections φ L s A' m p - squareCorrections φ L s A m p) ≤
              ENNReal.ofReal C * (driftStripNorm (κ' - κ) h +
                driftTensorNorm r h (A'.F - A.F) + driftTensorNorm r h (A'.G - A.G)) := by
  obtain ⟨c, hR, hc, hhR, _, reg⟩ := hReg φ hφ F d hd
  refine ⟨c, 2*hR, hc, by positivity, fun h hh hSmall => ?_⟩
  obtain ⟨ε, hε, L₀, reg⟩ := reg (h / 2) (half_pos hh) (by linarith)
  refine ⟨ε, hε, L₀, fun L _ hL B hB => ?_⟩
  obtain ⟨R, hR, reg⟩ := reg L hL B hB
  have hfac : 0 ≤ inputFoldFactor h :=
    (foldFactor_nonneg 1 (h / 2)).trans (le_max_left _ _)
  refine ⟨R * (1 + inputFoldFactor h), by positivity, ?_⟩
  intro κ κ' A A' hκ hκ' hK hK' hs hs' m hm r hA s p
  let P := Periods.square (L * (s + 3)) (L * (s + 3))
  let V := squarePeriods s
  have hInput (n : ℕ) (hn : n = 4 ∨ n = 6) :
      IsDriftTensor (h / 2) (A.entry n) ∧ IsDriftTensor (h / 2) (A'.entry n) ∧
      driftTensorNorm r (h / 2) (A.entry n) ≤ ENNReal.ofReal B ∧
      driftTensorNorm r (h / 2) (A'.entry n) ≤ ENNReal.ofReal B := by
    have hnpos : 0 < n := by rcases hn with rfl | rfl <;> decide
    have hMono := tensorNorm_rate_mono (d := d) r (fun _ _ => Real.sqrt_nonneg _) hnpos
      (show h / 2 ≤ h by linarith)
    obtain ⟨⟨hNA, hLA⟩, ⟨hNA', hLA'⟩, hBA, hBA'⟩ := hA n hn
    exact ⟨⟨(hMono _).trans_lt hNA, hLA⟩, ⟨(hMono _).trans_lt hNA', hLA'⟩,
      (hMono _).trans hBA, (hMono _).trans hBA'⟩
  have hCoarse : P.IsCoarse (ordinaryGrid φ L) V := ObsFold.square_coarse φ L (s + 3)
  have hLine := ((reg κ κ' A A' hκ hκ' hK hK' hInput m hm).2 P V hCoarse) p
  have hBase := hLine.2.1 0 (by decide) 0 (by simp)
  have hDiff := hLine.2.2
  simp only [iteratedDeriv_zero, mix_zero, pow_zero, mul_one] at hBase
  simp only [mix_zero, mix_one] at hDiff
  have hDistance := folded_input_distance_le P hh hK' hK hs' hs
    (even_of_turn fun x => (hκ'.2.2.1 x).1)
    (even_of_turn fun x => (hκ.2.2.1 x).1)
    (hA 4 (.inl rfl)).2.1 (hA 4 (.inl rfl)).1
    (hA 6 (.inr rfl)).2.1 (hA 6 (.inr rfl)).1
  change driftTensorNorm V.dist c _ ≤ _ ∧ driftTensorNorm V.dist c _ ≤ _
  constructor
  · refine hBase.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith only [mul_nonneg hR.le hfac]
  · rw [show h / 2 / 2 = h / 4 by ring] at hDiff
    have he : (∑ j ∈ ({2, 4, 6} : Finset ℕ),
        driftTensorNorm P.dist (h / 4) ((A.fold P).entry j - (A'.fold P).entry j)) =
        ∑ j ∈ ({2, 4, 6} : Finset ℕ),
          driftTensorNorm P.dist (h / 4) ((A'.fold P).entry j - (A.fold P).entry j) :=
      Finset.sum_congr rfl fun j _ => tensorNorm_sub_comm _ _ _ _
    rw [he] at hDiff
    refine hDiff.trans ((mul_le_mul_of_nonneg_left hDistance zero_le).trans ?_)
    rw [← mul_assoc, ENNReal.ofReal_mul hR.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (by linarith : inputFoldFactor h ≤ 1 + inputFoldFactor h)) zero_le)
      zero_le

end SigmaModel.DriftMapOneStepBounds
