module

public import SigmaModel.Statements.Drift.Map
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Drift.MapFolding.FoldedPositivity
import SigmaModel.Proofs.Drift.MapFolding.SummableSchur
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# Scalar inputs for DriftMapFolding

L2310–L2325 and L2435. At every permitted side the covariance and the
prediction fold exactly. Every finite Gaussian uses a positive covariance.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapFold

theorem scalar_radius_mono {F : FormClass} {h a b : ℝ} {κ : Lattice → ℝ}
    (hab : a ≤ b) (hκ : IsDriftScalar F h a κ) : IsDriftScalar F h b κ := by
  obtain ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆⟩ := hκ
  exact ⟨h₁, h₂, h₃, κ₀, h₄, h₅, h₆.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem scalar_abs_summable {F : FormClass} {h ε : ℝ} {κ : Lattice → ℝ}
    (hh : 0 ≤ h) (hκ : IsDriftScalar F h ε κ) : Summable (fun z => |κ z|) := by
  refine hκ.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun z => ?_
  apply le_mul_of_one_le_right (abs_nonneg _)
  exact Real.one_le_exp (mul_nonneg hh (Finset.sum_nonneg fun _ _ => abs_nonneg _))

theorem folding_scalar_inputs (hSchurBounds : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ → ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      ∃ ag : ℕ → ℝ, (ordinaryGrid φ L).IsRegular ag ∧
        ∀ κ, IsDriftScalar F h ε κ →
          let g := ordinaryGrid φ L
          ∃ C, g.IsCovariance κ C ∧
            Summable (fun x => |g.nextForm C x| * Real.exp (2 * c * euclNorm x)) ∧
            (∀ x, g.nextForm C (-x) = g.nextForm C x) ∧
            (∀ x y, |C x y| ≤ A * (L : ℝ) ^ 2 * Real.exp (-c * euclNorm (x - y) / L)) ∧
            (∀ x Y, |g.pred C x Y| +
              L * (∑ a, |g.pred C (x + unitStep a) Y - g.pred C x Y|) ≤
                A * Real.exp (-c * euclNorm (g.index x - Y))) ∧
            ∀ {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
              [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
              (P : Periods X) (P' : Periods Y), P.IsCoarse g P' →
              let Q := driftAverageMatrix g P P'
              let K := Matrix.of (foldKernel P.lift P.proj (convKer κ))
              let C' := (K + Qᵀ * Q)⁻¹
              C'.PosSemidef ∧
              foldKernel P.lift P.proj C = C' ∧
              (foldKernel P.lift P'.proj (g.pred C) : Matrix X Y ℝ) = C' * Qᵀ ∧
              (1 - Q * C' * Qᵀ : Matrix Y Y ℝ) =
                foldKernel P'.lift P'.proj (convKer (g.nextForm C)) := by
  classical
  obtain ⟨cs, hs₀, hcs, hhs, hSchur⟩ := hSchurBounds φ hφ F
  obtain ⟨ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  let h₀ := min hs₀ (F.rate / 8)
  have hf := F.rate_pos
  refine ⟨cs, h₀, hcs, lt_min hhs (by positivity), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro h hh hh₀
  obtain ⟨εs, A, hεs, hA, Ls, hL⟩ := hSchur h hh (hh₀.trans (min_le_left _ _))
  obtain ⟨εp, hεp, hPos⟩ := DriftSchur.inputElliptic F hh
  refine ⟨min εs εp, A, lt_min hεs hεp, hA, max Lg Ls, fun L hLs => ?_⟩
  let g := ordinaryGrid φ L
  have hg := (hGrid L ((le_max_left _ _).trans hLs)).1
  refine ⟨ag, hg, fun κ hκ => ?_⟩
  have hκs := scalar_radius_mono (min_le_left εs εp) hκ
  have hκp := scalar_radius_mono (min_le_right εs εp) hκ
  obtain ⟨C, hC, _, hNext, _, hSym, hCov, hPred⟩ :=
    (hL L ((le_max_right _ _).trans hLs)).1 κ hκs
  have hn (p : Fin 2 → ℝ) : 0 ≤ latticeSymbol p :=
    Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (p i)]
  have hp (p : Fin 2 → ℝ) (h : ∀ i, |p i| ≤ Real.pi) : 0 ≤ formSymbol κ p :=
    (mul_nonneg (by have := F.lower_pos; positivity) (hn p)).trans (hPos κ hκp p h).1
  refine ⟨C, hC, hNext, FreeStep.even_of_turn (fun z => (hSym z).1), hCov, hPred, ?_⟩
  intro X Y _ _ _ _ _ _ P P' hPP
  let Q := driftAverageMatrix g P P'
  have ha := scalar_abs_summable hh.le hκ
  have he := FreeStep.even_of_turn (fun z => (hκ.2.2.1 z).1)
  obtain ⟨hCF, hPF, hSF⟩ := fold_summable_step hg ha hC P P' hPP
  rw [hCF] at hPF hSF
  exact ⟨drift_fold_covariance_posSemidef P Q ha he hp, hCF, hPF, hSF⟩

end SigmaModel.DriftMapFold
