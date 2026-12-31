module

public import SigmaModel.Statements.Drift.MapMatching
public import SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
import all SigmaModel.Proofs.Drift.MapRegularity.DirectionNormalization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Multilinearity in the matching comparison, L2285–L2286

The coefficient error is measured on unit directions; multilinearity
extends the comparison to arbitrary inserted vectors.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapMatching

open DriftMapRegularity

private theorem tensor_normalize {d m : ℕ} (f : (Fin m → Amb d) → ℝ)
    (hf : ∃ A : (Amb d) [×m]→L[ℝ] ℝ, ∀ w, f w = A w) (w : Fin m → Amb d) :
    f w = directionFactor w * f (normalizedDirections w) := by
  obtain ⟨A, hA⟩ := hf
  have he : (fun i => (1 + ‖w i‖) • normalizedDirections w i) = w := by
    funext i
    have hp : (1 + ‖w i‖) ≠ 0 := by positivity
    simp [normalizedDirections, smul_smul, hp]
  rw [hA, hA]
  calc
    A w = A (fun i => (1 + ‖w i‖) • normalizedDirections w i) := congrArg A he.symm
    _ = _ := A.map_smul_univ _ _

theorem eval_entry_normalize {d m : ℕ} {T : DriftSeries d Lattice} {h : ℝ}
    (hT : IsDriftJetLocal h T) (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (I : Fin m → Lattice) (w : Fin m → Amb d) (t : ℝ) :
    (T.eval t).entry m I w = directionFactor w * (T.eval t).entry m I (normalizedDirections w) := by
  rcases hm with rfl | rfl | rfl
  · have he (i : Fin 2) : (1 + ‖w i‖) • normalizedDirections w i = w i := by
      have hp : (1 + ‖w i‖) ≠ 0 := by positivity
      simp [normalizedDirections, smul_smul, hp]
    simp only [DriftTensors.entry, directionFactor, Fin.prod_univ_two]
    conv_lhs => rw [← he 0, ← he 1]
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  · simp only [DriftTensors.entry, DriftSeries.eval]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [tensor_normalize (T.F j I) ((hT.2.1 j).2.1 I) w]
    ring
  · exact tensor_normalize (T.G I) (hT.2.2.2.1 I) w

theorem plane_entry_normalize {d m L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    {T M : DriftTensors d Lattice} {t : ℝ} (hM : IsDriftPlaneMap φ L T t M)
    (hm : m = 2 ∨ m = 4 ∨ m = 6) (I : Fin m → Lattice) (w : Fin m → Amb d) :
    M.entry m I w = directionFactor w * M.entry m I (normalizedDirections w) := by
  refine tendsto_nhds_unique (hM m hm I w)
    (((hM m hm I (normalizedDirections w)).const_mul (directionFactor w)).congr fun s => ?_)
  exact (derivative_normalization _ _ w).symm

end SigmaModel.DriftMapMatching
