module

public import SigmaModel.Defs.Gradient

/-! Homogeneity and nonnegativity of the response minimum used at L5643. -/

public section

open MeasureTheory

namespace SigmaModel

theorem responseMin_smul {ι : Type*} {n : ℕ} [MeasurableSpace ι]
    (μ : Measure (Config ι n)) (X : Config ι n → ℂ) (z : ℝ)
    {c : ℂ} (hc : c ≠ 0) :
    responseMin μ (fun q => c * X q) z = ‖c‖ ^ 2 * responseMin μ X z := by
  classical
  let E (X : Config ι n → ℂ) (p : WithLp 2 (FunL2 μ × FormL2 μ)) :=
    ‖p.snd‖ ^ 2 + z * ∫ q, ‖X q - p.fst q‖ ^ 2 ∂μ
  have scale (p : WithLp 2 (FunL2 μ × FormL2 μ)) :
      E (fun q => c * X q) (c • p) = ‖c‖ ^ 2 * E X p := by
    change ‖c • p.snd‖ ^ 2 + z * ∫ q, ‖c * X q - (c • p.fst) q‖ ^ 2 ∂μ =
      ‖c‖ ^ 2 * E X p
    have he : (fun q => ‖c * X q - (c • p.fst) q‖ ^ 2) =ᵐ[μ]
        fun q => ‖c‖ ^ 2 * ‖X q - p.fst q‖ ^ 2 := by
      filter_upwards [Lp.coeFn_smul c p.fst] with q hq
      rw [hq]
      change ‖c * X q - c * p.fst q‖ ^ 2 = _
      rw [← mul_sub, norm_mul, mul_pow]
    rw [integral_congr_ae he, integral_const_mul, norm_smul, mul_pow]
    unfold E
    ring
  have hset :
      {e | ∃ p ∈ gradGraph μ, e = E (fun q => c * X q) p} =
        (fun e => ‖c‖ ^ 2 * e) '' {e | ∃ p ∈ gradGraph μ, e = E X p} := by
    ext e
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨E X (c⁻¹ • p), ⟨_, (gradGraph μ).smul_mem _ hp, rfl⟩, ?_⟩
      change ‖c‖ ^ 2 * E X (c⁻¹ • p) = _
      rw [← scale, smul_smul, mul_inv_cancel₀ hc, one_smul]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨c • p, (gradGraph μ).smul_mem _ hp, (scale p).symm⟩
  change sInf {e | ∃ p ∈ gradGraph μ, e = E (fun q => c * X q) p} = _
  rw [hset]
  change sInf ((fun e => ‖c‖ ^ 2 * e) '' {e | ∃ p ∈ gradGraph μ, e = E X p}) =
    ‖c‖ ^ 2 * sInf {e | ∃ p ∈ gradGraph μ, e = E X p}
  open scoped Pointwise in
  exact Real.sInf_smul_of_nonneg (sq_nonneg ‖c‖) _
end SigmaModel
