module

public import SigmaModel.Statements.Step.Restore
public import SigmaModel.Proofs.Step.BulkTests.AngleJet
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! # RawBulkTests (L2116–L2120)

The aligned jet bounds control both axial affine tests, and the anchored
regularity budget then gives absolute summability.
-/

public section

namespace SigmaModel

namespace RawBulkTests

private theorem coordinate_le_weight (μ : Fin 2) (x Y : Lattice) :
    |((x μ - Y μ : ℤ) : ℝ)| ≤ (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 := by
  obtain ⟨z, hz, he⟩ := ObsLoads.graphDist_witness Periods.plane Y x
  change z = x - Y at hz
  subst z
  have hcoord : (x μ - Y μ).natAbs ≤ stepNorm (x - Y) := by
    fin_cases μ <;> simp [stepNorm]
  have hreal : |((x μ - Y μ : ℤ) : ℝ)| ≤ (stepNorm (x - Y) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hcoord
  rw [ObsLoads.graphDist_symm Periods.plane x Y, ← he]
  exact hreal.trans ((le_add_of_nonneg_left zero_le_one).trans
    (by
      simpa only [pow_one] using (pow_le_pow_right₀
        (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x - Y)))) (show 1 ≤ 8 by decide))))

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem test_bounds (R : Restoration 𝕜 n) {r : ℕ} {s N : ℝ}
    (hr : 2 ≤ r) (hu : 0 < R.u)
    (hraw : R.raw.IsRegular Periods.plane r R.M R.u s N)
    (B : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ)
    (hB : ∀ Y P E, Periods.plane.JetLe r R.u Y E (R.raw Y P E) (B Y P E))
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ‖R.testValue (R.raw Y P E)‖ ≤ B Y P E ∧
      ∀ μ, ‖R.testSlope μ Y (R.raw Y P E)‖ ≤ B Y P E / R.u ^ 2 := by
  have hq : ∀ f ∈ E, ‖Periods.plane.diff (fun _ => tilt R.frame 0) f‖ < 4 * R.u := by
    intro f _
    simpa [Periods.diff] using (show 0 < 4 * R.u by positivity)
  refine ⟨LogSmooth.jet_value (hB Y P E) hu _ hq, ?_⟩
  intro μ
  apply angleLine_second_le R.frame hr hu _ (fun x => coordinate_le_weight μ x Y) (hB Y P E)
  exact (angleLine_contDiffAt R.frame _ (hraw.smooth Y P E _ hq 1)).of_le (by exact_mod_cast hr)

end RawBulkTests

theorem RawBulkTests.proof : RawBulkTests.Stmt := by
  intro 𝕜 _ n R r s N hr hu hs hraw
  obtain ⟨B, hB, hsum⟩ := hraw.bound
  intro Y
  have htest := RawBulkTests.test_bounds R hr hu hraw B hB Y
  have hpos (p : Finset Lattice × Finset (EdgeOf Lattice)) : 0 ≤ B Y p.1 p.2 :=
    (norm_nonneg _).trans (htest p.1 p.2).1
  have hb : Summable (fun p : Finset Lattice × Finset (EdgeOf Lattice) => B Y p.1 p.2) := by
    refine summable_of_sum_le hpos (c := N) fun S => ?_
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hsum Y S)
    exact le_mul_of_one_le_left (hpos p) (Real.one_le_exp (by positivity))
  refine ⟨hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => (htest p.1 p.2).1), ?_⟩
  intro μ
  exact (hb.div_const (R.u ^ 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun p => (htest p.1 p.2).2 μ)

end SigmaModel
