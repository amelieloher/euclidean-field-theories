module

public import SigmaModel.Defs.FieldLocal.Paths

/-!
# Schwartz multiplication for `FieldLocalIdentification` and cutoff versions (L8311–L8313)



-/

public section

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace SigmaModel

namespace FieldLocalProof

theorem smul_apply (ψ g : 𝓢(E2, ℂ)) (x : E2) :
    SchwartzMap.smulLeftCLM ℂ ψ g x = ψ x * g x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]

theorem mul_eq_self (ψ g : 𝓢(E2, ℂ)) (h : Set.EqOn ψ (fun _ => 1) (tsupport g)) :
    SchwartzMap.smulLeftCLM ℂ ψ g = g := by
  ext x
  rw [smul_apply]
  by_cases hx : x ∈ tsupport g
  · rw [h hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem mul_mul_eq (ψ φ g : 𝓢(E2, ℂ)) (h : Set.EqOn ψ (fun _ => 1) (tsupport φ)) :
    SchwartzMap.smulLeftCLM ℂ ψ (SchwartzMap.smulLeftCLM ℂ φ g) =
      SchwartzMap.smulLeftCLM ℂ φ g := by
  ext x
  rw [smul_apply, smul_apply]
  by_cases hx : x ∈ tsupport φ
  · rw [h hx, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx]; ring

theorem smul_support (ψ g : 𝓢(E2, ℂ)) :
    tsupport (SchwartzMap.smulLeftCLM ℂ ψ g) ⊆ tsupport ψ := by
  apply closure_mono
  intro x hx
  by_contra h
  apply hx
  rw [smul_apply, Function.notMem_support.mp h, zero_mul]

theorem smul_compact {ψ : 𝓢(E2, ℂ)} (hψ : HasCompactSupport ψ) (g : 𝓢(E2, ℂ)) :
    HasCompactSupport (SchwartzMap.smulLeftCLM ℂ ψ g) :=
  hψ.of_isClosed_subset (isClosed_tsupport _) (smul_support ψ g)

end FieldLocalProof

end SigmaModel
