module

public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds
public import SigmaModel.Proofs.Spin.Source.ProjectedPrediction

/-!
# Tensor and longitudinal source bounds from scalar estimates
L3483–L3500. Unit-norm scalar projections control the full tensor;
the longitudinal projection is the fixed-centre harmonic.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction
open scoped RealInnerProductSpace

/-- All linear contractions determine the norm of an element of an inner-product space. -/
theorem norm_le_of_scalar_contractions {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ L : E →L[ℝ] ℝ, ‖L‖ ≤ 1 → |L x| ≤ C) : ‖x‖ ≤ C := by
  by_cases hx : x = 0
  · simpa [hx] using hC
  let L := innerSL ℝ (‖x‖⁻¹ • x)
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hL : ‖L‖ ≤ 1 := by
    rw [show L = innerSL ℝ (‖x‖⁻¹ • x) from rfl, innerSL_apply_norm, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le), inv_mul_cancel₀ hx₀.ne']
  have he : L x = ‖x‖ := by
    rw [show L x = inner ℝ (‖x‖⁻¹ • x) x from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    field_simp
  simpa only [he, abs_of_nonneg (norm_nonneg x)] using h L hL

/-- The value and fixed-centre derivative are controlled by the same family
of scalar estimates for both noise orders. -/
theorem source_component_bounds {S : Finset Lattice} {n l : ℕ}
    (hn : 2 ≤ n) (Y : S) (V : Config S n)
    (E : (S → Amb n) → Tensor n l) (hE : DifferentiableAt ℝ E (ambientConfig V))
    (u : S → Amb n) (hu₀ : u Y = 0) (g C M : ℝ) (hg : 0 ≤ g) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (H : ∀ (L₁ : Tensor n l →L[ℝ] ℝ), ‖L₁‖ ≤ 1 →
      ∀ r : Fin 5, r = 1 ∨ r = 2 →
        (r = 2 → ∀ z, L₁ z = inner ℝ z (harmonic l (V Y : Amb n))) →
        |L₁ (E (ambientConfig V))| ≤ C * g ^ (r.val + 2) * M ^ 6 ∧
        |L₁ (fderiv ℝ E (ambientConfig V) u)| ≤ C * g ^ (r.val + 2) * M ^ 6) :
    ‖E (ambientConfig V)‖ ≤ C * g ^ 3 * M ^ 6 ∧
    |spinParallel Y E (ambientConfig V)| ≤ C * g ^ 4 * M ^ 6 ∧
    ‖fderiv ℝ E (ambientConfig V) u‖ ≤ C * g ^ 3 * M ^ 6 ∧
    |fderiv ℝ (spinParallel Y E) (ambientConfig V) u| ≤ C * g ^ 4 * M ^ 6 := by
  let P := innerSL ℝ (harmonic l (V Y : Amb n))
  have hP : ‖P‖ ≤ 1 := by
    rw [show P = innerSL ℝ (harmonic l (V Y : Amb n)) from rfl, innerSL_apply_norm]
    exact norm_harmonic_le _ _
  have hPe (z : Tensor n l) : P z = inner ℝ z (harmonic l (V Y : Amb n)) := by
    change inner ℝ (harmonic l (V Y : Amb n)) z = _
    exact real_inner_comm z (harmonic l (V Y : Amb n))
  have hp := H P hP 2 (Or.inr rfl) (fun _ => hPe)
  have h₁ : ‖E (ambientConfig V)‖ ≤ C * g ^ 3 * M ^ 6 :=
    norm_le_of_scalar_contractions _ _ (by positivity) (fun L hL =>
      (H L hL 1 (Or.inl rfl) (by intro h; contradiction)).1)
  have h₂ : ‖fderiv ℝ E (ambientConfig V) u‖ ≤ C * g ^ 3 * M ^ 6 :=
    norm_le_of_scalar_contractions _ _ (by positivity) (fun L hL =>
      (H L hL 1 (Or.inl rfl) (by intro h; contradiction)).2)
  have hpow : (2 : Fin 5).val + 2 = 4 := by decide
  refine ⟨h₁, ?_, h₂, ?_⟩
  · change |inner ℝ (E (ambientConfig V)) (harmonic l (V Y : Amb n))| ≤ _
    simpa only [hPe, hpow] using hp.1
  · rw [longitudinal_fixed_centre_deriv hn Y V E hE u hu₀]
    simpa only [hPe, hpow] using hp.2

end SigmaModel.SpinSource
