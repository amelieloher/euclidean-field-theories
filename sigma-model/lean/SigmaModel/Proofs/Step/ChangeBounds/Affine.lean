module

public import SigmaModel.Proofs.Step.BulkTests.AngleJet
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
public import SigmaModel.Defs.Step.Restore

/-! Axial tests and short affine compensations (L2116–L2126). -/

public section

namespace SigmaModel.ChangeBudget

open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

private theorem coordinate_le (μ : Fin 2) (x Y : Lattice) :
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
    (by simpa only [pow_one] using (pow_le_pow_right₀
        (le_add_of_nonneg_right (Nat.cast_nonneg (stepNorm (x - Y)))) (show 1 ≤ 8 by decide))))

/-- Affine tests of an arbitrary regular plane term, without a normalization premise. -/
theorem term_tests (R : Restoration 𝕜 n) {r : ℕ}
    (hr : 2 ≤ r) (hu : 0 < R.u) (F : TermFamily 𝕜 n Lattice)
    (hF : F.IsLocal Periods.plane r R.u)
    (B : Lattice → Finset Lattice → Finset (EdgeOf Lattice) → ℝ)
    (hB : ∀ Y P E, Periods.plane.JetLe r R.u Y E (F Y P E) (B Y P E))
    (Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) :
    ‖R.testValue (F Y P E)‖ ≤ B Y P E ∧
      ∀ μ, ‖R.testSlope μ Y (F Y P E)‖ ≤ B Y P E / R.u ^ 2 := by
  have hq : ∀ f ∈ E, ‖Periods.plane.diff (fun _ => tilt R.frame 0) f‖ < 4 * R.u := by
    intro f _
    simpa [Periods.diff] using (show 0 < 4 * R.u by positivity)
  refine ⟨LogSmooth.jet_value (hB Y P E) hu _ hq, ?_⟩
  intro μ
  apply RawBulkTests.angleLine_second_le R.frame hr hu _ (fun x => coordinate_le μ x Y)
    (hB Y P E)
  exact (RawBulkTests.angleLine_contDiffAt R.frame _
    (hF.smooth Y P E _ hq 1)).of_le (by exact_mod_cast hr)

private theorem tangent_le_chord (q : Config (Site 0 0) n) (o x : Site 0 0) :
    ‖tangAt q o x‖ ≤ ‖(q x : Amb n) - q o‖ := by
  unfold tangAt tang
  let a := inner ℝ (q o : Amb n) (q x : Amb n)
  have hab : inner ℝ (q x : Amb n) (q o : Amb n) = a := real_inner_comm _ _
  have h₁ : ‖(q x : Amb n) - a • (q o : Amb n)‖ ^ 2 = 1 - a ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, hab, norm_smul, Real.norm_eq_abs]
    simp only [norm_eq_of_mem_sphere, mul_one, one_pow, sq_abs]
    ring
  have h₂ : ‖(q x : Amb n) - q o‖ ^ 2 = 2 - 2 * a := by
    rw [norm_sub_sq_real, hab]
    simp
    ring
  change ‖(q x : Amb n) - a • (q o : Amb n)‖ ≤ _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
    simp only [← pow_two, h₁, h₂]
    nlinarith [sq_nonneg (a - 1)])

/-- A single-axis compensation has its natural quadratic bound on the two incident bonds. -/
theorem axisSquare_short (μ : Fin 2) (Y : Lattice) (V : Config Lattice n) {u : ℝ}
    (h₁ : ‖Periods.plane.diff V (Y, μ)‖ ≤ u)
    (h₂ : ‖Periods.plane.diff V (Y - unitStep μ, μ)‖ ≤ u) :
    ‖(axisSquare μ Y V : 𝕜)‖ ≤ u ^ 2 := by
  have hf := tangent_le_chord (Periods.plane.extend V) (toPlane Y)
    (toPlane Y + step 0 0 μ)
  have hb := tangent_le_chord (Periods.plane.extend V) (toPlane Y)
    (toPlane Y - step 0 0 μ)
  have hf' : ‖tangAt (Periods.plane.extend V) (toPlane Y) (toPlane Y + step 0 0 μ)‖ ≤ u := by
    refine hf.trans ?_
    change ‖(V (toLattice (toPlane Y + step 0 0 μ)) : Amb n) -
      V (toLattice (toPlane Y))‖ ≤ u
    rw [LocSiteSums.toLattice_add, LocSiteSums.toLattice_toPlane, LocSiteSums.toLattice_step]
    exact h₁
  have hb' : ‖tangAt (Periods.plane.extend V) (toPlane Y) (toPlane Y - step 0 0 μ)‖ ≤ u := by
    refine hb.trans ?_
    rw [norm_sub_rev]
    change ‖(V (toLattice (toPlane Y)) : Amb n) -
      V (toLattice (toPlane Y - step 0 0 μ))‖ ≤ u
    have he : toLattice (toPlane Y - step 0 0 μ) = Y - unitStep μ := by
      have h := LocSiteSums.toLattice_add (toPlane Y - step 0 0 μ) (step 0 0 μ)
      rw [sub_add_cancel, LocSiteSums.toLattice_toPlane, LocSiteSums.toLattice_step] at h
      exact eq_sub_of_add_eq h.symm
    rw [LocSiteSums.toLattice_toPlane, he]
    simpa [Periods.diff, Periods.tip, Periods.step, Periods.plane] using h₂
  rw [RCLike.norm_ofReal, abs_of_nonneg (by unfold axisSquare; positivity)]
  unfold axisSquare
  dsimp only
  have hfa := pow_le_pow_left₀ (norm_nonneg _) hf' 2
  have hba := pow_le_pow_left₀ (norm_nonneg _) hb' 2
  nlinarith

end SigmaModel.ChangeBudget
