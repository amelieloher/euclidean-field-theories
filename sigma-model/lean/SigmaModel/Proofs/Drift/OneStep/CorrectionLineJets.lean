module

public import SigmaModel.Proofs.Drift.OneStep.SquareCorrections
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Uniform line jet bounds for the finite corrections

L2341–L2348. The folded line bounds keep the plane input
distance as their derivative budget, including the first and
second derivatives used at L2400–L2408.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard

theorem square_line_jet_bounds (hReg : DriftMapRegularity.Stmt)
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
          ∀ (s : ℕ) (p : Fin 2) (j : ℕ), j ≤ 3 → ∀ u ∈ Set.Icc (0 : ℝ) 1,
            let P := Periods.square (L * (s + 3)) (L * (s + 3))
            let V := squarePeriods s
            let Q := driftAverageMatrix (ordinaryGrid φ L) P V
            driftTensorNorm V.dist c (fun I w => iteratedDeriv j (fun t =>
              let D := driftFiniteCorrections Q ((A.fold P).mix (A'.fold P) t) m
              (if p = 0 then D.1 else D.2) I w) u) ≤
              ENNReal.ofReal C * (driftStripNorm (κ' - κ) h +
                driftTensorNorm r h (A'.F - A.F) + driftTensorNorm r h (A'.G - A.G)) ^ j := by
  obtain ⟨c, hR, hc, hhR, _, reg⟩ := hReg φ hφ F d hd
  refine ⟨c, 2 * hR, hc, by positivity, fun h hh hSmall => ?_⟩
  obtain ⟨ε, hε, L₀, reg⟩ := reg (h / 2) (half_pos hh) (by linarith)
  refine ⟨ε, hε, L₀, fun L _ hL B hB => ?_⟩
  obtain ⟨R, hR, reg⟩ := reg L hL B hB
  let D := max 1 (inputFoldFactor h)
  refine ⟨R * D ^ 3, by positivity, ?_⟩
  intro κ κ' A A' hκ hκ' hK hK' hs hs' m hm r hA s p j hj u hu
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
  have hB := hLine.2.1 j hj u hu
  have hDistance := folded_input_distance_le P hh hK' hK hs' hs
    (even_of_turn fun x => (hκ'.2.2.1 x).1)
    (even_of_turn fun x => (hκ.2.2.1 x).1)
    (hA 4 (.inl rfl)).2.1 (hA 4 (.inl rfl)).1
    (hA 6 (.inr rfl)).2.1 (hA 6 (.inr rfl)).1
  rw [show h / 2 / 2 = h / 4 by ring] at hB
  have he : (∑ j ∈ ({2, 4, 6} : Finset ℕ),
      driftTensorNorm P.dist (h / 4) ((A.fold P).entry j - (A'.fold P).entry j)) =
      ∑ j ∈ ({2, 4, 6} : Finset ℕ),
        driftTensorNorm P.dist (h / 4) ((A'.fold P).entry j - (A.fold P).entry j) :=
    Finset.sum_congr rfl fun j _ => tensorNorm_sub_comm _ _ _ _
  rw [he] at hB
  refine hB.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left' hDistance j) zero_le).trans ?_)
  rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul hR.le, ENNReal.ofReal_pow (by dsimp [D]; positivity)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
  exact (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (le_max_right 1 (inputFoldFactor h))) j).trans
    (pow_le_pow_right' (by simp) hj)

end SigmaModel.DriftMapOneStepBounds
