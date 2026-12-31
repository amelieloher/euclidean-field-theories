module

public import SigmaModel.Proofs.Drift.OneStep.FoldTimePath
public import SigmaModel.Proofs.Drift.OneStep.ScalarTimeNeighborhood
public import SigmaModel.Proofs.Drift.OneStep.FiniteTimeCoefficients
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.Ward.Fold
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Obs.FreeStep.Grid

/-!
# Smooth finite time jets of a localized series

L2375–2408. The finite precision and correction paths are smooth
near time zero, with a radius allowed to depend on the localized
input. Positivity follows from the scalar neighborhood.
-/

public section

open Filter
open scoped Topology Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep

theorem square_time_corrections_smooth {d L : ℕ} [NeZero L]
    {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {h : ℝ} (hh : 0 < h) (T : DriftSeries d Lattice) (hT : IsDriftJetLocal h T)
    (s : ℕ)
    (hPos : ∀ᶠ t in 𝓝 (0 : ℝ),
      let P := Periods.square (L * (s+3)) (L * (s+3))
      let V := squarePeriods s
      let Q := driftAverageMatrix (ordinaryGrid φ L) P V
      let H := Matrix.of ((T.eval t).fold P).K + Qᵀ * Q
      IsUnit H ∧ H⁻¹.PosSemidef) :
    let P := Periods.square (L * (s+3)) (L * (s+3))
    let V := squarePeriods s
    let Q := driftAverageMatrix (ordinaryGrid φ L) P V
    (∀ m p I w, ContDiffAt ℝ 2 (fun t =>
      let D := driftFiniteCorrections Q ((T.eval t).fold P) m
      (if p = (0 : Fin 2) then D.1 else D.2) I w) 0) ∧
    (∀ᶠ t in 𝓝 (0 : ℝ), ∀ m, m = 4 ∨ m = 6 → ∀ I,
      ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, ((T.eval t).fold P).entry m I w = A w) := by
  intro P V Q
  let K (j : Fin 3) := foldKernel P.lift P.proj (T.K j)
  let F (j : Fin 2) := driftFoldTensor P (T.F j)
  let G := driftFoldTensor P T.G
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
  have hF (j : Fin 2) := DriftPlaneMap.fold_tensor_multilinear (m := 3) P hh (hT.2.1 j)
  have hG := DriftPlaneMap.fold_tensor_multilinear (m := 5) P hh hT.2.2
  have he (t : ℝ) : (T.eval t).fold P = finiteJetEval K F G t := folded_eval_polynomial hh hT P t
  have hU : IsUnit (Matrix.of (finiteJetEval K F G 0).K + Qᵀ * Q) := by
    rw [← he]
    exact (mem_of_mem_nhds hPos).1
  have hCov : ∀ᶠ t in 𝓝 (0 : ℝ),
      ((Matrix.of (finiteJetEval K F G t).K + Qᵀ * Q)⁻¹ : Matrix _ _ ℝ).PosSemidef :=
    hPos.mono fun t ht => by rw [← he]; exact ht.2
  refine ⟨fun m p I w => ?_, Eventually.of_forall fun t m hm I => ?_⟩
  · simp only [he]
    exact finite_jet_corrections_smooth weight hw site K F G hF hG Q hQ hU hCov p I w 2
  · rcases hm with rfl | rfl
    · obtain ⟨A, hA⟩ := hF 0 I
      obtain ⟨B, hB⟩ := hF 1 I
      exact ⟨A+t • B, fun w => by simp only [he, finiteJetEval, DriftTensors.entry, F, hA, hB,
        add_apply, smul_apply, smul_eq_mul]⟩
    · obtain ⟨A,hA⟩ := hG I
      exact ⟨A, fun w => by simp only [he, finiteJetEval, DriftTensors.entry, G, hA]⟩

end SigmaModel.DriftMapOneStepBounds
