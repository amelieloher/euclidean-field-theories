module

public import Phi44.Proofs.S1314.Generator.Ito.RiemannSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform partitions for time integrals in Itô's formula

The Itô expansion in paper line 4993 uses left evaluations on adjacently
partitioned time intervals. This records the endpoint and mesh identities
used in the drift and noise sums.
-/

open Filter Topology Finset Set

namespace Phi44.Proofs.Generator.Ito

/-- Step length of the uniform partition with `m + 1` intervals. -/
@[expose] public noncomputable def ouItoMesh (r t : ℝ) (m : ℕ) : ℝ :=
  (t - r) / ((m : ℝ) + 1)

/-- Time at index `k` in the uniform partition. -/
@[expose] public noncomputable def ouItoTime (r t : ℝ) (m k : ℕ) : ℝ :=
  r + k * ouItoMesh r t m

public theorem ou_itoMesh_nonneg {r t : ℝ} (hrt : r ≤ t) (m : ℕ) : 0 ≤ ouItoMesh r t m :=
  div_nonneg (sub_nonneg.mpr hrt) (by positivity)

public theorem ou_itoMesh_tendsto (r t : ℝ) :
    Tendsto (ouItoMesh r t) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat (t - r))
  unfold ouItoMesh
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using h

public theorem ou_itoTime_zero (r t : ℝ) (m : ℕ) : ouItoTime r t m 0 = r := by
  simp only [ouItoTime, Nat.cast_zero, zero_mul, add_zero]

public theorem ou_itoTime_succ (r t : ℝ) (m k : ℕ) :
    ouItoTime r t m (k + 1) = ouItoTime r t m k + ouItoMesh r t m := by
  simp only [ouItoTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

public theorem ou_itoTime_last (r t : ℝ) (m : ℕ) : ouItoTime r t m (m + 1) = t := by
  rw [ouItoTime, ouItoMesh, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  ring

public theorem ou_itoTime_mem {r t : ℝ} (hrt : r ≤ t) (m : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    ouItoTime r t m k ∈ Icc r t := by
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (ou_itoMesh_nonneg hrt m)), ?_⟩
  have hk' : (k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ ouItoTime r t m (m + 1) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hk' (ou_itoMesh_nonneg hrt m)) r
    _ = t := ou_itoTime_last r t m

public theorem ou_ito_grid_integral {r t : ℝ} (hrt : r ≤ t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc r t)) :
    Tendsto (fun m => ∑ k ∈ range (m + 1), f (ouItoTime r t m k) * ouItoMesh r t m)
      atTop (𝓝 (∫ u in r..t, f u)) := by
  simpa only [ouItoTime, ouItoMesh, mul_comm _ ((t - r) / _), Finset.mul_sum] using
    ou_tendsto_riemann_sum hrt hf

end Phi44.Proofs.Generator.Ito
