module

public import SigmaModel.Proofs.Exp.WeightFactor.JetPairs
public import SigmaModel.Defs.Exp.Weight

/-! # Optional-factor comparison from the exponent jet (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All three optional real exponent factors are smooth. -/
theorem powerPart_smooth (p : Fin 3) (r : ℕ) :
    ContDiff ℝ r (StepOn.powerPart p : ℝ → ℝ) := by
  unfold StepOn.powerPart
  split
  · exact contDiff_id
  · split
    · exact (contDiff_id.pow 2).div_const _
    · exact (((contDiff_iff_contDiffAt.mpr fun x =>
        (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt).sub contDiff_const).sub
          contDiff_id).sub ((contDiff_id.pow 2).div_const _)

/-- The power of an exponent and its real-to-scalar cast commute. -/
theorem powerPart_cast {𝕜 : Type} [RCLike 𝕜] (p : Fin 3) (v : ℝ) :
    StepOn.powerPart p (v : 𝕜) = (StepOn.powerPart p v : ℝ) := by
  unfold StepOn.powerPart
  split
  · rfl
  · split
    · simp only [RCLike.ofReal_div,RCLike.ofReal_pow,RCLike.ofReal_ofNat]
    · have he : NormedSpace.exp (v : 𝕜) = (NormedSpace.exp v : ℝ) := by
        simpa only [RCLike.algebraMap_eq_ofReal] using
          (NormedSpace.map_exp (algebraMap ℝ 𝕜) RCLike.continuous_ofReal v).symm
      simp only [RCLike.ofReal_sub,RCLike.ofReal_one,RCLike.ofReal_div,RCLike.ofReal_pow,
        RCLike.ofReal_ofNat,he]

/-- A bounded real exponent and a small exponent difference give the same smallness
for the optional power part. -/
theorem powerPart_difference (r : ℕ) (p : Fin 3) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (f g : E → ℝ) (x : E) (t : ℝ),
      LiftFlatScore.JetAt r f x B → LiftFlatScore.JetAt r g x B →
      LiftFlatScore.JetAt r (fun z => f z-g z) x t →
      LiftFlatScore.JetAt r (fun z => StepOn.powerPart p (f z)-StepOn.powerPart p (g z)) x
        (C*t) := by
  let S := Icc (-B) B
  obtain ⟨C,hC,h⟩ := compact_composition_difference (E := E) r
    (StepOn.powerPart p : ℝ → ℝ) S isCompact_Icc (convex_Icc _ _)
    (fun y _ => (powerPart_smooth p (r+1)).contDiffAt) B hB
  refine ⟨C,hC,fun f g x t hf hg hd => ?_⟩
  have hf₀ : f x ∈ S := by
    apply abs_le.mp
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf.norm_le 0 (Nat.zero_le r)
  have hg₀ : g x ∈ S := by
    apply abs_le.mp
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hg.norm_le 0 (Nat.zero_le r)
  exact h f g x t hf₀ hg₀ hf hg hd

/-- The scalar type does not affect the optional-factor jet modulus for real exponents. -/
theorem cast_real_jet {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {f : E → ℝ} {x : E} {B : ℝ}
    (h : LiftFlatScore.JetAt r f x B) :
    LiftFlatScore.JetAt r (fun z => (f z : 𝕜)) x B := by
  let L : ℝ →ₗᵢ[ℝ] 𝕜 := RCLike.ofRealLI
  refine ⟨L.toContinuousLinearMap.contDiff.contDiffAt.comp x h.smooth,fun j hj => ?_⟩
  change ‖iteratedFDeriv ℝ j (L.toContinuousLinearMap ∘ f) x‖ ≤ B
  rw [L.toContinuousLinearMap.iteratedFDeriv_comp_left h.smooth (by exact_mod_cast hj),
    L.norm_compContinuousMultilinearMap]
  exact h.norm_le j hj

end SigmaModel.WeightFactor
