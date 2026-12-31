module

public import SigmaModel.Proofs.Drift.OneStep.WeightedMatrix
public import SigmaModel.Proofs.Drift.OneStep.SchurLineEntry
import SigmaModel.Proofs.Drift.MapRegularity.ScalarKernels

/-!
# Averaging a localized matrix insertion

L2348. The fine kernel decay transfers to the block scale
after averaging the two external arguments.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapOneStepBounds

open Bg DriftMapRegularity

theorem average_matrix_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (V : Periods Y) (hPV : P.IsCoarse g V)
    {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (K : Matrix X X ℝ)
    (hK : KernelBound P.dist a K B B) (x y : Y) :
    let Q := driftAverageMatrix g P V
    |(Q*K*Qᵀ) x y| ≤
      (∑ j : g.block, ∑ l : g.block, Real.exp (a * euclNorm (l.val-j.val))) *
        B * Real.exp (-(a*g.side) * V.dist x y) := by
  classical
  intro Q
  let E (j l : g.block) := Real.exp (a * euclNorm (l.val-j.val))
  let W := Real.exp (-(a*g.side) * V.dist x y)
  let site := ObsEnergy.blockSiteEquiv hg.lawful hPV
  have hw (j : g.block) : 0 ≤ g.weight j := ObsEnergy.grid_weight_nonneg hg j
  have hw₁ (j : g.block) : g.weight j ≤ 1 := by
    have h := Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
    rw [ObsEnergy.grid_weight_sum hg] at h
    exact h
  rw [schur_average_entries hg P V hPV K]
  have hAbs : |∑ j : g.block, ∑ l : g.block,
      g.weight j * g.weight l * K (site (x,j)) (site (y,l))| ≤
      ∑ j : g.block, ∑ l : g.block,
        |g.weight j * g.weight l * K (site (x,j)) (site (y,l))| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
  refine hAbs.trans (le_trans (b := ∑ j : g.block, ∑ l : g.block, E j l * B * W) ?_ ?_)
  · apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hw j) (hw l))]
    have hEntry := matrix_bound_entry hK (site (x,j)) (site (y,l))
    have he := fine_bound_to_coarse hg.lawful P V hPV x y j l ha
    refine (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_mul_of_nonneg_right (hw₁ j) (hw l)).trans (by simpa using hw₁ l))).trans
      (hEntry.trans ((mul_le_mul_of_nonneg_left he hB).trans_eq ?_))
    change B * (E j l * W) = E j l * B * W
    ring
  · simp only [Finset.sum_mul, E, W]
    exact le_rfl

end SigmaModel.DriftMapOneStepBounds
