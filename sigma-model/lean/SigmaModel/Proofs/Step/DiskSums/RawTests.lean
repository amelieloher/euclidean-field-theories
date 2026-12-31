module

public import SigmaModel.Proofs.Step.DiskSums.CauchyMajorant
public import SigmaModel.Proofs.Step.DiskHolomorphic.Scalars
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Exp.LogSmooth.Structural

/-! Uniform extraction on an interior disk (L2116–L2120, L7005–L7009, L7030). -/

public section

namespace SigmaModel.DiskSums

open Classical

/-- The affine coordinate estimate of Step/BulkTests/Proof.lean. -/
private theorem coordinate_le_weight (μ : Fin 2) (x Y : Lattice) :
    |((x μ - Y μ : ℤ) : ℝ)| ≤ (1 + (Periods.plane.graphDist x Y : ℝ)) ^ 8 := by
  obtain ⟨z, hz, he⟩ := ObsLoads.graphDist_witness Periods.plane Y x
  change z = x - Y at hz
  subst z
  have hcoord : (x μ - Y μ).natAbs ≤ stepNorm (x - Y) := by
    fin_cases μ <;> simp [stepNorm]
  have hreal : |((x μ - Y μ : ℤ) : ℝ)| ≤ (stepNorm (x - Y) : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hcoord
  rw [ObsLoads.graphDist_symm Periods.plane x Y, ← he]
  exact hreal.trans ((le_add_of_nonneg_left zero_le_one).trans
    (by simpa only [pow_one] using (pow_le_pow_right₀
      (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x - Y)))) (show 1 ≤ 8 by decide))))

variable {n r : ℕ} {X : StepData} {D : ℂ → BulkPart ℂ n} {U : Set ℂ}
variable {e v : Amb n} (h : IsFrame e v)

abbrev Key := Finset Lattice × Finset (EdgeOf Lattice)

@[expose] noncomputable def value (Y : Lattice) (p : Key) (z : ℂ) : ℂ :=
  (X.restoration (D z) h).testValue ((X.restoration (D z) h).raw Y p.1 p.2)

@[expose] noncomputable def slope (Y : Lattice) (μ : Fin 2) (p : Key) (z : ℂ) : ℂ :=
  (X.restoration (D z) h).testSlope μ Y ((X.restoration (D z) h).raw Y p.1 p.2)

/-- Extracted tests have the raw anchored bound, with two threshold factors for the slope. -/
theorem raw_test_sum_bound {z : ℂ} {N : ℝ} (hr : 2 ≤ r) (hu : 0 < X.u')
    (hraw : (X.onPlane (D z)).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 N)
    (Y : Lattice) (S : Finset Key) :
    (∑ p ∈ S, ‖value (X := X) (D := D) h Y p z‖) ≤ N ∧
      ∀ μ, (∑ p ∈ S, ‖slope (X := X) (D := D) h Y μ p z‖) ≤ N / X.u' ^ 2 := by
  obtain ⟨B, hB, hsum⟩ := hraw.bound
  have hb := hsum Y S
  simp only [zero_mul, Real.exp_zero, one_mul] at hb
  have hq (E : Finset (EdgeOf Lattice)) :
      ∀ f ∈ E, ‖Periods.plane.diff (fun _ => tilt h 0) f‖ < 4 * X.u' := by
    intro f _
    simpa [Periods.diff] using (show 0 < 4 * X.u' by positivity)
  refine ⟨(Finset.sum_le_sum fun p _ => ?_).trans hb, ?_⟩
  · exact LogSmooth.jet_value (hB Y p.1 p.2) hu _ (hq _)
  · intro μ
    calc
      _ ≤ ∑ p ∈ S, B Y p.1 p.2 / X.u' ^ 2 := by
        apply Finset.sum_le_sum
        intro p _
        apply RawBulkTests.angleLine_second_le h hr hu _ (fun x => coordinate_le_weight μ x Y)
          (hB Y p.1 p.2)
        exact (RawBulkTests.angleLine_contDiffAt h _
          (fun A => hraw.smooth Y p.1 p.2 _ (hq _) 1 A)).of_le (by exact_mod_cast hr)
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right hb (sq_nonneg _)

/-- Complex differentiability of both raw tests follows from the tested rotation jets. -/
theorem raw_test_holo (hr : 2 ≤ r) (hu : 0 < X.u')
    (hJ : DiskSmoothJets Periods.plane X.u' r U (fun z => (X.onPlane (D z)).smoothOut))
    {N : ℝ}
    (hraw : ∀ z ∈ U, (X.onPlane (D z)).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 N)
    (Y : Lattice) (p : Key) :
    DifferentiableOn ℂ (value (X := X) (D := D) h Y p) U ∧
      ∀ μ, DifferentiableOn ℂ (slope (X := X) (D := D) h Y μ p) U := by
  have hq : ∀ f ∈ p.2, ‖Periods.plane.diff (fun _ => tilt h 0) f‖ < 4 * X.u' := by
    intro f _
    simpa [Periods.diff] using (show 0 < 4 * X.u' by positivity)
  refine ⟨?_, fun μ => ?_⟩
  · refine (hJ Y p.1 p.2 (fun _ => tilt h 0) hq 0 (Nat.zero_le _) (fun _ _ => 0)).congr ?_
    intro z _
    simp only [iteratedFDeriv_zero_apply]
    rw [LogSmooth.rotation_zero]
    rfl
  · exact DiskHolomorphic.testSlope_holo h hu hr hJ
      (fun z hz => (hraw z hz).smooth) Y p.1 p.2 μ

/-- A single smaller radius works for the value and both affine tests at all anchors. -/
theorem raw_test_majorants (hr : 2 ≤ r) (hu : 0 < X.u')
    (hJ : DiskSmoothJets Periods.plane X.u' r U (fun z => (X.onPlane (D z)).smoothOut))
    {N : ℝ}
    (hraw : ∀ z ∈ U, (X.onPlane (D z)).smoothOut.IsRegular Periods.plane r X.M' X.u' 0 N)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (hsub : Metric.closedBall a R ⊆ U) :
    (∀ Y, DiskMajorized (Metric.ball a (R / 2)) (value (X := X) (D := D) h Y)) ∧
      ∀ Y μ, DiskMajorized (Metric.ball a (R / 2)) (slope (X := X) (D := D) h Y μ) := by
  refine ⟨fun Y => ?_, fun Y μ => ?_⟩
  · apply DiskMajorized.of_holomorphic_sum_bound hR
      (fun p => (raw_test_holo h hr hu hJ hraw Y p).1.mono hsub)
    intro z hz S
    exact (raw_test_sum_bound h hr hu (hraw z (hsub hz)) Y S).1
  · apply DiskMajorized.of_holomorphic_sum_bound hR
      (fun p => ((raw_test_holo h hr hu hJ hraw Y p).2 μ).mono hsub)
    intro z hz S
    exact (raw_test_sum_bound h hr hu (hraw z (hsub hz)) Y S).2 μ

end SigmaModel.DiskSums
