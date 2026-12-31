module

public import Phi44.Proofs.S8b.Exports.Wave

/-!
# Symmetric energies give odd forces of the wave's character

The symmetry claim for the force remainder in paper line 2612.
-/

open scoped ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {R : TorusField N → ℝ}

private theorem exports_partial_neg (hR : Differentiable ℝ R) (he : ∀ φ, R (-φ) = R φ)
    (x : TorusSite N) (φ : TorusField N) :
    sitePartial x R (-φ) = -sitePartial x R φ := by
  let L := -(ContinuousLinearMap.id ℝ (TorusField N))
  have hL (ψ : TorusField N) : L ψ = -ψ := rfl
  have hRL : R ∘ L = R := funext fun ψ => he ψ
  have h := (hR (L φ)).hasFDerivAt.comp φ (L.hasFDerivAt (x := φ))
  have hd := congrArg (fun D : TorusField N →L[ℝ] ℝ => D (Pi.single x 1)) h.fderiv
  simp only [hRL, ContinuousLinearMap.comp_apply, hL, map_neg, ← neg_eq_iff_eq_neg] at hd
  exact hd.symm

private theorem exports_partial_translate (hR : Differentiable ℝ R)
    (he : ∀ (y : TorusSite N) (φ : TorusField N), R (fun x => φ (x + y)) = R φ)
    (x y : TorusSite N) (φ : TorusField N) :
    sitePartial x R (fun w => φ (w + y)) = sitePartial (x + y) R φ := by
  classical
  let L : TorusField N →L[ℝ] TorusField N :=
    ContinuousLinearMap.pi fun w => ContinuousLinearMap.proj (w + y)
  have hL (ψ : TorusField N) : L ψ = fun w => ψ (w + y) := rfl
  have hRL : R ∘ L = R := funext fun ψ => he y ψ
  have hdir : L (Pi.single (x + y) 1) = Pi.single x 1 := by
    funext w
    simp only [hL, Pi.single_apply, add_left_inj]
  have h := (hR (L φ)).hasFDerivAt.comp φ (L.hasFDerivAt (x := φ))
  have hd := congrArg (fun D : TorusField N →L[ℝ] ℝ => D (Pi.single (x + y) 1)) h.fderiv
  simp only [hRL, ContinuousLinearMap.comp_apply, hdir, hL] at hd
  exact hd.symm

/-- The derivative contracted against the wave is smooth, odd, and equivariant under translations. -/
public theorem exports_force_symmetries (hR : ContDiff ℝ ∞ R)
    (he : ∀ φ, R (-φ) = R φ)
    (htr : ∀ (y : TorusSite N) (φ : TorusField N), R (fun x => φ (x + y)) = R φ)
    (j : TorusSite N) :
    let F (φ : TorusField N) := ∑ x, waveCoeff j x * (sitePartial x R φ : ℂ)
    ContDiff ℝ ∞ F ∧ (∀ φ, F (-φ) = -F φ) ∧
      ∀ (y : TorusSite N) (φ : TorusField N), F (fun x => φ (x + y)) =
        Complex.exp (-(wavePhase j y * Complex.I)) * F φ := by
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiff.sum fun x _ => contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((hR.fderiv_right (by simp)).clm_apply contDiff_const))
  · intro φ
    simp only [exports_partial_neg (hR.differentiable (by simp)) he, Complex.ofReal_neg, mul_neg,
      Finset.sum_neg_distrib]
  · intro y φ
    change (∑ x, waveCoeff j x * (sitePartial x R (fun w => φ (w + y)) : ℂ)) = _
    simp only [exports_partial_translate (hR.differentiable (by simp)) htr]
    exact exports_wave_translate j y (fun x => sitePartial x R φ)

end Phi44.Proofs
