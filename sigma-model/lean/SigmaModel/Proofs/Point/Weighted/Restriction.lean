module

public import SigmaModel.Proofs.Cost.Adjoint.Arrays
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Restriction of square-integrable arrays for PointProjectWeighted (L7575–L7587).
The restriction to the labels in a region preserves membership in Lᵖ. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointWeighted

open FormCalc CostAdjoint

/-- Reading a box array on the restriction of its exterior configuration recovers its
original entries at the box labels. -/
theorem boxArr_self_restrict {t w n d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Finset (Site t w)) (U : Config (Site t w) n → Idx (Site t w) n d → 𝕜)
    (η : Config (Site t w) n) :
    boxArr Q U η (Q.restrict η) = fun I => U η (idxIn Q I) := by
  have h : glue Q (Q.restrict η) η = η := by
    funext x
    by_cases hx : x ∈ Q <;> simp [glue, hx]
  funext I
  change U (glue Q (Q.restrict η) η) (idxIn Q I) = _
  rw [h]

/-- Restriction and the finite-dimensional array normalization preserve Lᵖ membership. -/
theorem memLp_boxArr_self_restrict {t w n d : ℕ} [NeZero t] [NeZero w]
    {𝕜 : Type*} [RCLike 𝕜]
    {μ : Measure (Config (Site t w) n)} {s : ℝ≥0∞}
    (Q : Finset (Site t w)) {U : Config (Site t w) n → Idx (Site t w) n d → 𝕜}
    (hU : MemLp U s μ) :
    MemLp (fun η => arr (boxArr Q U η (Q.restrict η))) s μ := by
  simp_rw [boxArr_self_restrict]
  apply MemLp.of_eval_piLp
  intro I
  simpa only [arr, WithLp.ofLp_toLp] using
    ((memLp_pi_iff.mp hU) (idxIn Q I)).const_mul
      (((Real.sqrt d.factorial)⁻¹ : ℝ) : 𝕜)

end SigmaModel.PointWeighted
