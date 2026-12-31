module

public import SigmaModel.Statements.Step.Formal
import all SigmaModel.Proofs.Step.Symmetry.Bounds
import SigmaModel.Proofs.Obs.Covariance.Covariance
import SigmaModel.Proofs.Obs.TorusStep.TorusStep
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Energy.PrecisionKernel

/-!
# Uniform formal kernel bounds, L1962–L1963 and L2238

At a fixed grid, the exponential kernel bounds can be chosen uniformly over
regular steps. Adapted from Step/Symmetry/Bounds.lean in sigma-model.

-/

public section

namespace SigmaModel.DriftTorusMatch

open StepSymmetry
open scoped Matrix

/-- A fixed regular grid and step class determine an exponential bound for
every plane formal input. -/
theorem uniform_smallOn (𝒞 : StepClass) (hValid : 𝒞.IsValid)
    (g : StepGrid) (hgrid : g.IsRegular 𝒞.A) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧
      ∀ (O : StepOps Lattice Lattice) (κ : Lattice → ℝ)
        (C : Lattice → Lattice → ℝ) (ε ε' : EdgeCoef),
      O.IsRegularStep g 𝒞.A 𝒞.F 𝒞.c₀ 𝒞.c 𝒞.B κ C ε ε' →
      O.SmallOn g Periods.plane Periods.plane r B := by
  obtain ⟨a, K, ha, hK, hCov⟩ := Covariance.proof 𝒞.A 𝒞.F g.side
  have hg := hgrid.lawful
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hside' : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  let r := min a (𝒞.c / g.side)
  have hr : 0 < r := lt_min ha (div_pos hValid.c_pos hside)
  have hra : r ≤ a := min_le_left _ _
  have hrc : r ≤ 𝒞.c :=
    (min_le_right _ _).trans (div_le_self hValid.c_pos.le hside')
  have hrs : r * g.side ≤ 𝒞.c :=
    (le_div_iff₀ hside).mp (min_le_right _ _)
  obtain ⟨b, hb, hQ⟩ := avg_weighted hgrid r hr.le
  let B := K + b + K * b + 𝒞.B + Real.exp 𝒞.c * (𝒞.B / g.side) +
    Real.exp 𝒞.c * (𝒞.B * g.side)
  have hb₀ : 0 ≤ 𝒞.B := hValid.B_pos.le
  have he₁ : 0 ≤ Real.exp 𝒞.c * (𝒞.B / g.side) := by positivity
  have he₂ : 0 ≤ Real.exp 𝒞.c * (𝒞.B * g.side) := by positivity
  have hKb : 0 ≤ K * b := mul_nonneg hK.le hb
  have h1 : K ≤ B := by dsimp [B]; linarith
  have h2 : b ≤ B := by dsimp [B]; linarith
  have h3 : K * b ≤ B := by dsimp [B]; linarith
  have h4 : 𝒞.B ≤ B := by dsimp [B]; linarith
  have h5 : max (Real.exp 𝒞.c * (𝒞.B / g.side)) 𝒞.B ≤ B := by
    apply max_le
    · dsimp [B]; linarith
    · exact h4
  have h6 : Real.exp 𝒞.c * (𝒞.B * g.side) + 𝒞.B ≤ B := by dsimp [B]; linarith
  refine ⟨r, B, hr, hK.trans_le h1, ?_⟩
  intro O κ C ε ε' h
  obtain ⟨_, C', _, huniq, hC, _⟩ := hCov g hgrid rfl κ h.form
  rw [← huniq C h.cov] at hC
  obtain ⟨_, hC', hR, hR', hM, hM', hN⟩ := TorusStep.proof O g 𝒞.c₀ 𝒞.c 𝒞.B a K
    Lattice Lattice Periods.plane Periods.plane hValid.c_pos ha hg h.step.2.2.1
    h.exact h.bounded h.covariant
    ⟨C, ε, ε', h.step, hC,
      fun x y Z => ObsFold.cov_translate hgrid h.form h.cov Z x y⟩
    (plane_coarse g)
  rw [StepOps.fold_plane] at hC' hR hR' hM hM' hN
  have hCr := kernelLe_mono (ObsEnergy.dist_nonneg Periods.plane) hra le_rfl le_rfl hC'
  have hP := pred_weighted hg hr.le hK.le hb h.step.1 h.step.2.1 hCr hQ
  have hQr := h.step.2.2.1.symm ▸ hQ
  have hMf : KernelLe
      (fun (ρ : RowOf Lattice) (f : RowOf Lattice) =>
        Periods.plane.dist (rowSite ρ) (Periods.plane.blockBase g Periods.plane (rowSite f)))
      r (fun ρ f => O.isoM (Sum.inl ρ) f)
      (Real.exp 𝒞.c * (𝒞.B / g.side)) (Real.exp 𝒞.c * (𝒞.B * g.side)) :=
    kernel_relax hM (fun x y _ => by
      rw [← mul_div_assoc, le_div_iff₀ hside]
      simpa only [mul_right_comm r, Periods.blockBase, Periods.siteOf, add_zero] using
        mul_le_mul_of_nonneg_right hrs (ObsEnergy.dist_nonneg Periods.plane (rowSite x)
          (Periods.plane.blockBase g Periods.plane (rowSite y))))
  have hMc : KernelLe
      (fun Y (f : RowOf Lattice) => Periods.plane.dist
        (Periods.plane.blockBase g Periods.plane Y)
        (Periods.plane.blockBase g Periods.plane (rowSite f)))
      r (fun Y f => O.isoM (Sum.inr Y) f) 𝒞.B 𝒞.B :=
    kernel_relax hM' (fun Y f _ => by
      rw [base_dist hg, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hrs (ObsEnergy.dist_nonneg Periods.plane Y (rowSite f)))
  have hMsum := kernel_sum_rows (d := fun ρ (f : RowOf Lattice) =>
    Periods.plane.dist (Sum.elim rowSite (Periods.plane.blockBase g Periods.plane) ρ)
      (Periods.plane.blockBase g Periods.plane (rowSite f))) hMf hMc
  exact ⟨ObsEnergy.kernel_mono hCr h1 h1,
    ObsEnergy.kernel_mono hP h3 h3, ObsEnergy.kernel_mono hQr h2 h2,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hR,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hR',
    ObsEnergy.kernel_mono hMsum h5 h6,
    kernelLe_mono (fun _ _ => ObsEnergy.dist_nonneg _ _ _) hrc h4 h4 hN⟩

end SigmaModel.DriftTorusMatch
