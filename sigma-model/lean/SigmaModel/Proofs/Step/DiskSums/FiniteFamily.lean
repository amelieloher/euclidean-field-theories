module

public import SigmaModel.Defs.Step.DiskSplit
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Absolute majorants for finite linear combinations of strength powers (L7017–L7019). -/

public section

namespace SigmaModel

/-- A bounded coefficient vector in a fixed finite family of sequences has a common
summable majorant if every resulting sequence is absolutely summable. -/
theorem DiskMajorized.finite_coefficients {ι κ : Type} [Fintype κ] {U : Set ℂ}
    (a : κ → ι → ℂ) (c : ℂ → κ → ℂ) {B : ℝ}
    (hc : ∀ z ∈ U, ‖c z‖ ≤ B)
    (hs : ∀ z ∈ U, Summable fun i => ‖∑ k, c z k * a k i‖) :
    DiskMajorized U (fun i z => ∑ k, c z k * a k i) := by
  classical
  let F : (κ → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun v i => ∑ k, v k * a k i
      map_add' := fun v w => by
        funext i
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun d v => by
        funext i
        simp [Finset.mul_sum, mul_assoc] }
  let S : Submodule ℂ (κ → ℂ) :=
    { carrier := {v | Summable (F v)}
      zero_mem' := by
        change Summable (F 0)
        rw [map_zero]
        exact summable_zero
      add_mem' := by
        intro v w hv hw
        change Summable (F (v + w))
        rw [map_add]
        exact hv.add hw
      smul_mem' := by
        intro d v hv
        change Summable (F (d • v))
        rw [map_smul]
        exact hv.mul_left d }
  let b := Module.finBasis ℂ S
  let L (k : Fin (Module.finrank ℂ S)) : S →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (b.coord k)
  let N (i : ι) := ∑ k, (‖L k‖ * B) * ‖F (b k : κ → ℂ) i‖
  have hsum (k : Fin (Module.finrank ℂ S)) :
      Summable (fun i => ‖F (b k : κ → ℂ) i‖) :=
    (b k).property.norm
  refine ⟨N, summable_sum fun k _ => (hsum k).mul_left _, ?_⟩
  intro i z hz
  let v : S := ⟨c z, (summable_norm_iff.mp (hs z hz))⟩
  have hv : ‖v‖ ≤ B := hc z hz
  have he : F (c z) i = ∑ k, L k v * F (b k : κ → ℂ) i := by
    let F' : S →ₗ[ℂ] ℂ := (LinearMap.proj i).comp (F.comp S.subtype)
    have he' := congrArg F' (b.sum_repr v)
    rw [map_sum] at he'
    simp only [map_smul, smul_eq_mul] at he'
    exact he'.symm
  change ‖F (c z) i‖ ≤ N i
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((L k).le_opNorm v |>.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    (norm_nonneg _)

end SigmaModel
