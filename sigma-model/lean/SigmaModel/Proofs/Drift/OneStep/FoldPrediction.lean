module

public import SigmaModel.Proofs.Drift.OneStep.FoldNorms
public import SigmaModel.Proofs.Drift.OneStep.KernelNorm
public import SigmaModel.Proofs.Drift.OneStep.TensorNorm
public import SigmaModel.Statements.Drift.Ward
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.PlaneMap.Norms

/-!
# Higher diagonals on folded inputs

L2358–L2373 and L2410–L2418. Folding has a period-independent cost,
which is absorbed into the side threshold for the Ward contraction.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

theorem fold_four_bound {d : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} (hh : 0 < h) {T : DriftTensor d Lattice 4} (hT : IsDriftTensor h T) :
    driftTensorNorm P.dist (h / 4) (driftFoldTensor P T) ≤
      ENNReal.ofReal (foldFactor 3 h) * driftTensorNorm (fun x y => euclNorm (y - x)) h T :=
  (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
    (show h / 4 ≤ h / 2 by linarith) _).trans
    (foldNorm_scaled (n := 3) P hh hT.1.ne le_rfl)

theorem fold_six_bound {d : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} (hh : 0 < h) {T : DriftTensor d Lattice 6} (hT : IsDriftTensor h T) :
    driftTensorNorm P.dist (h / 4) (driftFoldTensor P T) ≤
      ENNReal.ofReal (foldFactor 5 h) * driftTensorNorm (fun x y => euclNorm (y - x)) h T :=
  (tensorNorm_rate_mono P.dist (DriftHighPrediction.dist_nonneg P) (by decide)
    (show h / 4 ≤ h / 2 by linarith) _).trans
    (foldNorm_scaled (n := 5) P hh hT.1.ne le_rfl)

theorem fold_two_bound {d : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (T : DriftTensors d Lattice) {h : ℝ} (hh : 0 < h) {k : Lattice → ℝ}
    (hK : T.K = convKer k)
    (hs : Summable (fun x => |k x| * Real.exp (h * FreeStep.latticeSize x)))
    (he : ∀ x, k (-x) = k x) :
    driftTensorNorm P.dist (h / 4) ((T.fold P).entry 2) ≤
      ENNReal.ofReal (foldFactor 1 (h / 2)) * driftStripNorm k h := by
  have hf := DriftSchur.stripNorm_finite hh hs he
  have hN : driftTensorNorm (fun x y => euclNorm (y - x)) (h / 2) (T.entry 2) ≤
      driftStripNorm k h := by
    rw [← ENNReal.ofReal_toReal hf]
    simp only [DriftTensors.entry, hK, convKer]
    exact scalar_entry_le hh ENNReal.toReal_nonneg hs he (ENNReal.ofReal_toReal hf).ge
  rw [fold_binary_entry]
  convert foldNorm_scaled (n := 1) P (half_pos hh) hf hN using 2; ring

/-- At fixed prediction, the folded quartic or sextic has diagonal factor (1/4),
measured against its plane input norm. -/
theorem folded_prediction_diagonal (hHigh : DriftHighPrediction.Stmt)
    (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ B : ℝ, 0 < B ∧
        let g := ordinaryGrid φ L
        let r := fun x y : Lattice => euclNorm (y - x)
        ∀ (κ k : Lattice → ℝ) (C : Lattice → Lattice → ℝ) (T : DriftTensors d Lattice)
          (m : ℕ), (m = 4 ∨ m = 6) →
          IsDriftScalar F (h / 4) ε κ → g.IsCovariance κ C →
          T.K = convKer k →
          Summable (fun x => |k x| * Real.exp (h * FreeStep.latticeSize x)) →
          (∀ x, k (-x) = k x) → IsDriftTensor h T.F → IsDriftTensor h T.G →
          ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
            [DecidableEq X] [DecidableEq Y] (P : Periods X) (U : Periods Y),
            P.IsCoarse g U → HasDriftWardAt (T.fold P) (m - 1) →
            (∀ I w (p : Equiv.Perm (Fin m)),
              (T.fold P).entry m (I ∘ p) (w ∘ p) = (T.fold P).entry m I w) →
            driftTensorNorm U.dist h
              (driftTensorPrediction (foldKernel P.lift U.proj (g.pred C)) ((T.fold P).entry m)) ≤
              ENNReal.ofReal (1 / 4) * driftTensorNorm r h (T.entry m) +
              ENNReal.ofReal B * (driftStripNorm k h +
                if m = 6 then driftTensorNorm r h T.F else 0) := by
  obtain ⟨c, a, hc, ha, high⟩ := hHigh φ hφ F d hd
  refine ⟨min c (4 * a), lt_min hc (by positivity), fun h hh hSmall => ?_⟩
  obtain ⟨ε, D, hε, hD, L₁, high⟩ := high (h / 4) (by positivity)
    (by linarith [hSmall.trans (min_le_right c (4 * a))])
  let E := max (foldFactor 3 h) (foldFactor 5 h)
  have hE : 0 ≤ E := (foldFactor_nonneg 3 h).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (4 * D * E))
  refine ⟨ε, hε, max L₁ n, fun L hL => ?_⟩
  obtain ⟨B, hB, high⟩ := high L ((le_max_left _ _).trans hL)
  let F := max 1 (max (foldFactor 1 (h / 2)) (foldFactor 3 h))
  have hF : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B * F, mul_pos hB hF, ?_⟩
  intro g r κ k C T m hm hκ hCov hK hk hEven hTf hTg X Y _ _ _ _ _ _ P U hCoarse hWard hSymm
  have hLreal : max 1 (4 * D * E) ≤ (L : ℝ) :=
    hn.trans (by exact_mod_cast (le_max_right L₁ n).trans hL)
  have hOne : 1 ≤ (L : ℝ) := (le_max_left _ _).trans hLreal
  have hml : 0 < m := by
    rcases hm with rfl | rfl
    · decide
    · decide
  have hPow : (L : ℝ) ≤ (L : ℝ) ^ (m - 3) := by
    rcases hm with rfl | rfl
    · norm_num
    · norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hOne) (sq_nonneg (L : ℝ)),
        mul_nonneg (sub_nonneg.mpr hOne) (show 0 ≤ (L : ℝ) by positivity)]
  have hQuarter : D / (L : ℝ) ^ (m - 3) * E ≤ 1 / 4 := by
    rw [div_mul_eq_mul_div]
    refine (div_le_iff₀ (zero_lt_one.trans_le (hOne.trans hPow))).mpr ?_
    linarith [(le_max_right 1 (4 * D * E)).trans hLreal]
  have hMult : ∀ I, ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, (T.fold P).entry m I w = A w := by
    rcases hm with rfl | rfl
    · exact DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh hTf
    · exact DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh hTg
  have htop : driftTensorNorm P.dist (h / 4) ((T.fold P).entry m) ≤
      ENNReal.ofReal E * driftTensorNorm r h (T.entry m) := by
    rcases hm with rfl | rfl
    · exact (fold_four_bound P hh hTf).trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
    · exact (fold_six_bound P hh hTg).trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le)
  have hlow₂ := fold_two_bound P T hh hK hk hEven
  have hlow₄ := fold_four_bound P hh hTf
  have hF₂ : foldFactor 1 (h / 2) ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hF₄ : foldFactor 3 h ≤ F := (le_max_right _ _).trans (le_max_right _ _)
  have hLow : driftTensorNorm P.dist (h / 4) ((T.fold P).entry 2) +
      (if m = 6 then driftTensorNorm P.dist (h / 4) ((T.fold P).entry 4) else 0) ≤
      ENNReal.ofReal F * (driftStripNorm k h + if m = 6 then driftTensorNorm r h T.F else 0) := by
    rw [mul_add]
    refine add_le_add (hlow₂.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hF₂) zero_le)) ?_
    split_ifs
    · exact hlow₄.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hF₄) zero_le)
    · rw [mul_zero]
  have hPred := (high κ C hκ hCov).2 P U hCoarse (T.fold P) m hm hWard hMult hSymm
  refine (tensorNorm_rate_mono U.dist (DriftHighPrediction.dist_nonneg U) hml
    (hSmall.trans (min_le_left _ _)) _).trans (hPred.trans ?_)
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left htop zero_le).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ D / (L : ℝ) ^ (m - 3))]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hQuarter) zero_le
  · rw [ENNReal.ofReal_mul hB.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left hLow zero_le

end SigmaModel.DriftMapOneStepBounds
