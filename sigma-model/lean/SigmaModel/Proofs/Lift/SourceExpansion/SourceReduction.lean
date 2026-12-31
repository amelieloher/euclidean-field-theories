module

public import SigmaModel.Proofs.Lift.SourceExpansion.AnchoredDerivative

/-!
# Anchoring the source expansion (L4005–L4006 and L4028–L4035)

The action remainder is differentiated once, and the output-only singular
polynomial disappears from the anchored source.
-/

public section

open Filter ContinuousLinearMap
open scoped Topology

namespace SigmaModel.LiftSource

open LiftFlatScore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centered source inherits the differentiated action error and the
polynomial model error. -/
theorem anchored_model_error (a : E →L[ℝ] E) (ha : ‖a‖ ≤ 1)
    (haa : ∀ x, a (a x) = a x) (F M : E → ℝ) (v : E → E)
    (s P₀ P₁ : E → ℝ) (g : ℝ) (x : E) (B C D : ℝ)
    (hF : ContDiffAt ℝ 3 F x) (hFa : ContDiffAt ℝ 3 F (a x))
    (hM : ContDiffAt ℝ 3 M x) (hMa : ContDiffAt ℝ 3 M (a x))
    (hva : ∀ y, a (v y) = a (v (a y)))
    (hs : ∀ᶠ y in 𝓝 x, s y = s (a y))
    (hv : JetAt 2 v x C) (hv' : JetAt 2 v (a x) C)
    (hR : JetAt 3 (fun y => (F y - M y) - (F (a y) - M (a y))) x B)
    (hR' : JetAt 3 (fun y => (F y - M y) - (F (a y) - M (a y))) (a x) B)
    (hD : JetAt 2 (fun y => fderiv ℝ M y (v y) - s y - P₀ y - g * P₁ y) x D)
    (hD' : JetAt 2 (fun y => fderiv ℝ M y (v y) - s y - P₀ y - g * P₁ y) (a x) D) :
    JetAt 2 (fun y => fderiv ℝ F y (v y) - fderiv ℝ F (a y) (v (a y)) -
      (P₀ y - P₀ (a y)) - g * (P₁ y - P₁ (a y))) x (8 * B * C + 2 * D) := by
  let R := fun y => (F y - M y) - (F (a y) - M (a y))
  let δ := fun y => fderiv ℝ M y (v y) - s y - P₀ y - g * P₁ y
  have hmain := anchored_deriv_jet a ha hR hR' hv hv'
  have hδa := JetAt.affine a (0 : E) (by simpa only [zero_add] using hD')
  have hδa' : JetAt 2 (fun y => δ (a y)) x D := by
    have h := hδa.mono (show D * max 1 ‖a‖ ^ 2 ≤ D by rw [max_eq_left ha]; norm_num)
    simpa only [zero_add] using h
  have h := hmain.add (hD.sub hδa')
  refine (h.congr ?_).mono (by ring_nf; exact le_rfl)
  have hFnear := hF.eventually (by simp)
  have hMnear := hM.eventually (by simp)
  have hFanear := a.continuous.continuousAt.preimage_mem_nhds
    (hFa.eventually (by simp))
  have hManear := a.continuous.continuousAt.preimage_mem_nhds
    (hMa.eventually (by simp))
  filter_upwards [hFnear, hMnear, hFanear, hManear, hs] with y hFy hMy hFay hMay hsy
  have hFdiff := hFy.differentiableAt (by simp)
  have hMdiff := hMy.differentiableAt (by simp)
  have hFadiff : DifferentiableAt ℝ F (a y) :=
    (show ContDiffAt ℝ 3 F (a y) from hFay).differentiableAt (by simp)
  have hMadiff : DifferentiableAt ℝ M (a y) :=
    (show ContDiffAt ℝ 3 M (a y) from hMay).differentiableAt (by simp)
  have he := anchored_deriv_identity a haa (F - M) v y (hFdiff.sub hMdiff)
    (hFadiff.sub hMadiff) (hva y)
  change (fderiv ℝ (F - M) y) (v y) - (fderiv ℝ (F - M) (a y)) (v (a y)) =
    fderiv ℝ R y (v y) - fderiv ℝ R (a y) (v (a y)) at he
  rw [fderiv_sub hFdiff hMdiff, fderiv_sub hFadiff hMadiff, sub_apply, sub_apply] at he
  change _ = fderiv ℝ R y (v y) - fderiv ℝ R (a y) (v (a y)) +
    (δ y - δ (a y))
  rw [← he]
  dsimp [δ]
  rw [hsy]
  ring

end SigmaModel.LiftSource

