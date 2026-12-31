module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuous parametrization of unit sublevels

Used for `GradMetricDual` at P2:L3499–3501.
-/

public section

namespace SigmaModel.GradMetricDual

/-- Project and rescale a fixed set onto each unit sublevel of a continuous,
quadratically homogeneous function. The projection must fix the sublevel,
which must be contained in the fixed set. -/
theorem exists_continuous_unitSublevel_image {A E : Type*}
    [TopologicalSpace A] [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] {s : Set A} {K : Set E} {T : A → Set E}
    {proj : A × E → E} {M : A × E → ℝ}
    (hproj : Continuous proj) (hM : Continuous M)
    (hhom : ∀ a v (c : ℝ), M (a, c • v) = c ^ 2 * M (a, v))
    (hsmul : ∀ a ∈ s, ∀ v ∈ T a, ∀ c : ℝ, c • v ∈ T a)
    (hinto : ∀ a ∈ s, ∀ v ∈ K, proj (a, v) ∈ T a)
    (hfix : ∀ a ∈ s, ∀ v ∈ T a, M (a, v) ≤ 1 → v ∈ K ∧ proj (a, v) = v) :
    ∃ N : A × E → E, Continuous N ∧
      ∀ a ∈ s, (fun v => N (a, v)) '' K = {v | v ∈ T a ∧ M (a, v) ≤ 1} := by
  let d : A × E → ℝ := fun p => max 1 (M (p.1, proj p))
  have hd (p : A × E) : 0 < d p := zero_lt_one.trans_le (le_max_left _ _)
  let N : A × E → E := fun p => (Real.sqrt (d p))⁻¹ • proj p
  refine ⟨N, ?_, ?_⟩
  · have hdcont : Continuous d :=
      continuous_const.max (hM.comp (continuous_fst.prodMk hproj))
    exact (hdcont.sqrt.inv₀ fun p => (Real.sqrt_pos.2 (hd p)).ne').smul hproj
  intro a ha
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hsmul a ha _ (hinto a ha u hu) _, ?_⟩
    change M (a, (Real.sqrt (d (a, u)))⁻¹ • proj (a, u)) ≤ 1
    rw [hhom, inv_pow, Real.sq_sqrt (hd (a, u)).le, ← div_eq_inv_mul]
    exact (div_le_one (hd (a, u))).2 (le_max_right _ _)
  · rintro ⟨hv, hMv⟩
    obtain ⟨hvK, hPv⟩ := hfix a ha v hv hMv
    exact ⟨v, hvK, by simp [N, d, hPv, max_eq_left hMv]⟩

end SigmaModel.GradMetricDual
