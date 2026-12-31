module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarLineAssembly
public import SigmaModel.Proofs.Drift.OneStep.FoldDistance
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.MapRegularity.ScalarKernels

/-!
# The scalar line estimates for the finite Schur matrix

L2310–2340. The inverse-line estimate is transferred to the coarse
Schur kernel by averaging both of its endpoints.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapRegularity FreeStep

theorem schur_average_entries {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (V : Periods Y) (hPV : P.IsCoarse g V)
    (C : Matrix X X ℝ) (x y : Y) :
    let Q := driftAverageMatrix g P V
    let site := ObsEnergy.blockSiteEquiv hg.lawful hPV
    (Q * C * Qᵀ) x y = ∑ j : g.block, ∑ k : g.block,
      g.weight j * g.weight k * C (site (x,j)) (site (y,k)) := by
  classical
  intro Q site
  have hQ : ∀ z k, Q z (site (z,k)) = g.weight k :=
    average_block_entry hg.lawful P V hPV
  have hB (z u : Y) (j : g.block) :
      Q z (site (u,j)) = if z = u then g.weight j else 0 := by
    by_cases he : z = u
    · subst u
      simp [hQ]
    · unfold Q driftAverageMatrix
      rw [ite_eq_right he]
      apply Finset.sum_eq_zero
      intro k hk
      have hne : P.siteOf g V z k ≠ site (u,j) := by
        rw [← ObsEnergy.blockSiteEquiv_apply hg.lawful hPV (z,⟨k,hk⟩)]
        exact fun h => he (congrArg Prod.fst (site.injective h))
      exact ite_eq_right hne
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [← site.sum_comp]
  simp_rw [← site.sum_comp (fun b => Q x b * C b _)]
  simp only [Fintype.sum_prod_type, hB]
  simp [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The coarse averages of an inverse line keep the uniform block derivative bound. -/
theorem schur_line_entry_bound {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {Ag : ℕ → ℝ} (hg : g.IsRegular Ag)
    (P : Periods X) (V : Periods Y) (hPV : P.IsCoarse g V)
    (C : ℝ → Matrix X X ℝ) (u : ℝ) (n j : ℕ) (hj : j ≤ n) (hj₀ : 0 < j)
    (c M δ : ℝ) (_hM : 0 ≤ M) (_hδ : 0 ≤ δ)
    (hSmooth : ∀ x y, ContDiffAt ℝ n (fun t => C t x y) u)
    (hBound : ∀ x y k l,
      |iteratedDeriv j (fun t => C t
        (ObsEnergy.blockSiteEquiv hg.lawful hPV (x,k))
        (ObsEnergy.blockSiteEquiv hg.lawful hPV (y,l))) u| ≤
        M * Real.exp (-c * V.dist x y) * δ ^ j)
    (x y : Y) :
    let Q := driftAverageMatrix g P V
    |iteratedDeriv j (fun t => (1 - Q * C t * Qᵀ : Matrix Y Y ℝ) x y) u| ≤
      M * Real.exp (-c * V.dist x y) * δ ^ j := by
  classical
  intro Q
  let site := ObsEnergy.blockSiteEquiv hg.lawful hPV
  let f (k l : g.block) (t : ℝ) :=
    g.weight k * g.weight l * C t (site (x,k)) (site (y,l))
  have hs (k l : g.block) : ContDiffAt ℝ j (f k l) u := by
    exact contDiffAt_const.mul ((hSmooth _ _).of_le (by exact_mod_cast hj))
  have he : (fun t => (1 - Q * C t * Qᵀ : Matrix Y Y ℝ) x y) =
      fun t => (1 : Matrix Y Y ℝ) x y - ∑ k, ∑ l, f k l t := by
    funext t
    rw [Matrix.sub_apply, schur_average_entries hg P V hPV]
  have hInner (k : g.block) : iteratedDeriv j (fun t => ∑ l, f k l t) u =
      ∑ l, iteratedDeriv j (f k l) u := iteratedDeriv_fun_sum (fun l _ => hs k l)
  have hOuter : iteratedDeriv j (fun t => ∑ k, ∑ l, f k l t) u =
      ∑ k, ∑ l, iteratedDeriv j (f k l) u := by
    exact (iteratedDeriv_fun_sum (fun k _ => ContDiffAt.sum fun l _ => hs k l)).trans
      (Finset.sum_congr rfl (fun k _ => hInner k))
  rw [he, iteratedDeriv_fun_sub contDiffAt_const
    (ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => hs k l),
    iteratedDeriv_const, ite_eq_right hj₀.ne', zero_sub, abs_neg, hOuter]
  have hAbs : |∑ k, ∑ l, iteratedDeriv j (f k l) u| ≤
      ∑ k, ∑ l, |iteratedDeriv j (f k l) u| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
  refine hAbs.trans ?_
  simp only [f, iteratedDeriv_const_mul_field, abs_mul]
  have hw (k : g.block) : 0 ≤ g.weight k := ObsEnergy.grid_weight_nonneg hg k
  simp_rw [abs_of_nonneg (hw _)]
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (hBound x y k l) (mul_nonneg (hw k) (hw l))).trans_eq ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ObsEnergy.grid_weight_sum hg, one_mul]

end SigmaModel.DriftMapOneStepBounds
