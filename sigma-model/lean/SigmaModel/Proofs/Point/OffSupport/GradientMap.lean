module

public import SigmaModel.Proofs.Point.OffSupport.Energy

/-! Bounded positive-time gradient of form heat, L7488. -/

public section

open scoped NNReal

namespace SigmaModel.RangeOffSupport

open Bg Spectrum

/-- The gradient of heat at positive time is a bounded linear map into the graph's
second Hilbert space. -/
theorem heat_gradient_map {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {G : Submodule ℂ (WithLp 2 (E × F))}
    {P : (ℝ≥0 → ℂ) → E →L[ℂ] E} (hP : IsFormCalculus G P)
    (t : ℝ) (ht : 0 < t) :
    ∃ T : E →L[ℂ] F, ∀ f, WithLp.toLp 2 (Spectrum.heat P t f, T f) ∈ G := by
  classical
  have hex (f : E) : ∃ d : F, WithLp.toLp 2 (Spectrum.heat P t f, d) ∈ G ∧
      t * ‖d‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    obtain ⟨d, hd, hb, _⟩ := SpectrumSmoothing.proof _ _ _ P hP t f ht
    exact ⟨d, hd, hb⟩
  choose D hD hb using hex
  let L : E →ₗ[ℂ] F :=
    { toFun := D
      map_add' := fun x y => by
        apply gradient_unique hP.graph (hD (x + y))
        simpa only [← WithLp.toLp_add, Prod.mk_add_mk, map_add] using
          G.add_mem (hD x) (hD y)
      map_smul' := fun c x => by
        apply gradient_unique hP.graph (hD (c • x))
        simpa only [← WithLp.toLp_smul, Prod.smul_mk, map_smul, RingHom.id_apply] using
          G.smul_mem c (hD x) }
  refine ⟨L.mkContinuous (Real.sqrt t⁻¹) (fun x => ?_), hD⟩
  change ‖D x‖ ≤ Real.sqrt t⁻¹ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ t⁻¹), ← div_eq_inv_mul]
  exact (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hb x)

end SigmaModel.RangeOffSupport
