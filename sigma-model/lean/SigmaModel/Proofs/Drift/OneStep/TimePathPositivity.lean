module

public import SigmaModel.Proofs.Drift.OneStep.SquareTimeSmooth
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.PlaneMap.Grid

/-!
# Positive finite time precision on the localized scalar path

L2310–2315 and L2375–2408. The form neighborhood gives a
positive covariance locally in time on every compatible quotient.
-/

public section

open Filter
open scoped Topology Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem time_path_positive {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε c R : ℝ} (hh : 0 < h) (hε : 0 < ε) (hc : 0 < c) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-c * euclNorm (y-x)))
    (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (hForm : IsForm F (T.K 0 0))
    (hAff₁ : driftAffine (T.K 1 0) = 0) (hAff₂ : driftAffine (T.K 2 0) = 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s : ℕ,
      let P := Periods.square (L * (s+3)) (L * (s+3))
      let V := squarePeriods s
      let Q := driftAverageMatrix (ordinaryGrid φ L) P V
      let H := Matrix.of ((T.eval t).fold P).K + Qᵀ * Q
      IsUnit H ∧ H⁻¹.PosSemidef := by
  have hRow (j : Fin 3) : Summable (fun x => |T.K j 0 x| * Real.exp (h * latticeSize x)) ∧
      (∑' x, T.K j 0 x) = 0 ∧
      ∀ x, T.K j 0 (quarterTurn x) = T.K j 0 x ∧ T.K j 0 (swapAxes x) = T.K j 0 x := by
    obtain ⟨k, hk, hs, hz, hsym⟩ := hT.1 j
    have he : T.K j 0 = k := by rw [hk]; funext x; simp [convKer]
    rw [he]
    exact ⟨hs, hz, hsym⟩
  have hBase : IsDriftScalar F h 0 (T.K 0 0) :=
    leading_isDriftScalar le_rfl hForm (scalar_row_conv hT 0) hT
  have hpath := scalar_polynomial_neighborhood hh hε hBase (hRow 1).1 (hRow 2).1
    (hRow 1).2.1 (hRow 2).2.1 (hRow 1).2.2 (hRow 2).2.2 hAff₁ hAff₂
  filter_upwards [hpath] with t ht s
  let P := Periods.square (L * (s+3)) (L * (s+3))
  let V := squarePeriods s
  obtain ⟨hn, C, hC, hCb⟩ := hsetup _ ht
  have he := finite_scalar_setup hg hh hc hR ht hn C hC hCb P V
    (ObsFold.square_coarse φ L (s+3))
  change IsUnit (Matrix.of ((T.eval t).fold P).K + _ ) ∧ _ 
  simp only [DriftTensors.fold, eval_scalar_row hT]
  exact ⟨he.1, he.2.1⟩

theorem square_schur_symmetric {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (Q : Matrix Y X ℝ) (C : Matrix X X ℝ)
    (hC : C.PosSemidef) :
    ∀ x y : Y, (1 - Q*C*Qᵀ : Matrix Y Y ℝ) x y = (1 - Q*C*Qᵀ : Matrix Y Y ℝ) y x := by
  have hCt : Cᵀ = C := by
    ext x y
    have h := congrFun (congrFun hC.isHermitian x) y
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using h
  have ht : (1 - Q*C*Qᵀ : Matrix Y Y ℝ)ᵀ = 1 - Q*C*Qᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hCt, Matrix.mul_assoc]
  intro x y
  exact (congrFun (congrFun ht x) y).symm

end SigmaModel.DriftMapOneStepBounds
