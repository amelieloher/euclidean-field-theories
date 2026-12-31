module

public import SigmaModel.Proofs.Drift.OneStep.CorrectionCoordinateData
public import SigmaModel.Proofs.Drift.OneStep.CorrectionFamilySmooth
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Smooth square corrections in localized coordinates

L2341–L2348. The scalar neighborhood supplies positivity, and
the finite multilinear polynomial formula gives joint smoothness.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem correction_coordinate_smooth {d L : ℕ} [NeZero L] {J : Type} [Fintype J]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {F : FormClass} {h ε a R : ℝ} (hh : 0 < h) (hε : 0 < ε) (ha : 0 < a) (hR : 0 ≤ R)
    (hsetup : ∀ k, IsDriftScalar F h ε k →
      (∀ p : Fin 2 → ℝ, (∀ i, |p i| ≤ Real.pi) → 0 ≤ formSymbol k p) ∧
      ∃ C, (ordinaryGrid φ L).IsCovariance k C ∧
        ∀ x y, |C x y| ≤ R * Real.exp (-a * euclNorm (y-x)))
    (S : CorrectionCoordinates d J h) (u : J → ℝ)
    (hu : IsDriftScalar F h 0 (S.scalar u)) (s m : ℕ) (p : Fin 2)
    (I : Fin m → Site (s+3) (s+3)) (w : Fin m → Amb d) (n : ℕ) :
    ContDiffAt ℝ n (fun v => squareCorrections φ L s (S.input v) m p I w) u := by
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let V := squarePeriods s
  let Q := driftAverageMatrix (ordinaryGrid φ L) P V
  let weight (j : ↥(ordinaryGrid φ L).block) := (ordinaryGrid φ L).weight j.val
  let site (y : Site (s+3) (s+3)) (j : ↥(ordinaryGrid φ L).block) :=
    P.siteOf (ordinaryGrid φ L) V y j.val
  have hw : ∑ j, weight j = 1 := by
    rw [show (∑ j, weight j) = ∑ j : ↥(ordinaryGrid φ L).block,
      (ordinaryGrid φ L).weight j.val from rfl,
      Finset.sum_coe_sort (ordinaryGrid φ L).block (fun j => (ordinaryGrid φ L).weight j),
      FreeStep.weight_sum hg]
  have hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0) := by
    funext y x
    rw [Finset.sum_coe_sort (ordinaryGrid φ L).block
      (fun j => if P.siteOf (ordinaryGrid φ L) V y j = x then (ordinaryGrid φ L).weight j else 0)]
    rfl
  have hNear := scalarFamily_neighborhood hh hε S.k S.K S.B S.hB S.hKs S.hz
    S.hSym S.hAff S.hNorm u hu
  have hCov : ∀ᶠ v in 𝓝 u,
      let H := Matrix.of (correctionFamily (S.A.fold P) (fun j => (S.D j).fold P) v).K + Qᵀ*Q
      IsUnit H ∧ H⁻¹.PosSemidef := by
    filter_upwards [hNear] with v hv
    obtain ⟨hn,C,hC,hCb⟩ := hsetup _ hv
    have h := finite_scalar_setup hg hh ha hR hv hn C hC hCb P V
      (ObsFold.square_coarse φ L (s+3))
    rw [← S.input_fold hh P v]
    simp only [DriftTensors.fold, S.input_scalar]
    exact ⟨h.1,h.2.1⟩
  simp only [squareCorrections, S.input_fold hh]
  exact correction_family_smooth weight hw site (S.A.fold P) (fun j => (S.D j).fold P) u
    (DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh S.hAF)
    (DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh S.hAG)
    (fun j => DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh (S.hDF j))
    (fun j => DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh (S.hDG j))
    Q hQ hCov p I w n

end SigmaModel.DriftMapOneStepBounds
