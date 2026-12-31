module

public import SigmaModel.Statements.Pred.Inverse
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry

/-!
# Analytic symbol for the heat kernel (P2:L2423)

Exponential decay supplies a uniform bounded strip. Kernel symmetry cancels
the linear real-part error under an imaginary shift.
-/

public section

namespace SigmaModel.CutHeat

open Bg FreeStep Complex

theorem size_eq_stepNorm (x : Lattice) : latticeSize x = stepNorm x := by
  simp [latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs, Int.cast_abs]

theorem planeForm_even {c B rate : ℝ} {κ : Lattice → ℝ}
    (h : Pred.PlaneForm c B rate (convKer κ)) (x : Lattice) : κ (-x) = κ x := by
  simpa [convKer] using h.1 x 0

theorem planeForm_symbol {c B rate : ℝ} (hB : 0 < B) (hr : 0 < rate)
    {κ : Lattice → ℝ} (h : Pred.PlaneForm c B rate (convKer κ)) :
    let M := B * DriftHighPrediction.latticeExpSum (rate / 2)
    StripSymbol (rate / 4) M (waveSymbol κ) ∧
      (∀ p ∈ momentumStrip (rate / 4), Summable fun x =>
        ‖(κ x : ℂ) * latticeWave p x‖) ∧ Summable (fun x => |κ x|) := by
  have hdom (x : Lattice) : |κ x| ≤ B * Real.exp (-rate * stepNorm x) := by
    simpa [convKer, ObsLoads.stepNorm_neg] using h.2.2.1 0 x
  have hsum := DriftHighPrediction.lattice_exp_summable (show 0 < rate / 2 by positivity)
  have hmajor (x : Lattice) :
      Real.exp (rate / 2 * euclNorm x) * |κ x| ≤
        B * Real.exp (-(rate / 2) * euclNorm x) := by
    calc
      _ ≤ Real.exp (rate / 2 * euclNorm x) * (B * Real.exp (-rate * stepNorm x)) :=
        mul_le_mul_of_nonneg_left (hdom x) (Real.exp_nonneg _)
      _ = B * Real.exp (rate / 2 * euclNorm x - rate * stepNorm x) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := by
        gcongr
        have he := ObsLoads.euclNorm_le_stepNorm x
        nlinarith
  have hbound (S : Finset Lattice) :
      ∑ x ∈ S, Real.exp (rate / 2 * euclNorm x) * |κ x| ≤
        B * DriftHighPrediction.latticeExpSum (rate / 2) := by
    calc
      _ ≤ ∑ x ∈ S, B * Real.exp (-(rate / 2) * euclNorm x) :=
        Finset.sum_le_sum fun _ _ => hmajor _
      _ ≤ ∑' x, B * Real.exp (-(rate / 2) * euclNorm x) :=
        (hsum.mul_left B).sum_le_tsum _ (fun _ _ => by positivity)
      _ = _ := tsum_mul_left
  have hSym := waveSymbol_of_sums (show 0 < rate / 2 by positivity) hbound
  have ha : rate / 2 / 2 = rate / 4 := by ring
  rw [ha] at hSym
  exact ⟨hSym.1, hSym.2.1, summable_abs_of_decay (by positivity) hbound⟩

end SigmaModel.CutHeat
