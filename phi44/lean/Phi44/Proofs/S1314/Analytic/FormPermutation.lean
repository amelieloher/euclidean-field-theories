module

public import Phi44.Defs.S1314.Symbol
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Relabeling the field in the weak form

The torus symmetries in line 4724 permute the field coordinates. The weak
gradient transforms by the same permutation, by changing variables in its
distributional identity.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace Phi44.Proofs

private abbrev fieldPerm {ι : Type*} (e : Equiv.Perm ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e

private theorem fieldPerm_apply {ι : Type*} (e : Equiv.Perm ι) (φ : ι → ℝ) (i : ι) :
    fieldPerm e φ i = φ (e.symm i) := by
  simpa only [e.apply_symm_apply] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) φ (e.symm i)

private theorem partialAt_fieldPerm_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
    (ψ : (ι → ℝ) → ℝ) (hd : Differentiable ℝ ψ) (x : ι) (φ : ι → ℝ) :
    partialAt (ψ ∘ (fieldPerm e).symm) (e x) (fieldPerm e φ) = partialAt ψ x φ := by
  let E := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have he : ⇑E = fieldPerm e := rfl
  have hes : ⇑E.symm = (fieldPerm e).symm := rfl
  rw [← he, ← hes]
  unfold partialAt
  have h := (hd (E.symm (E φ))).hasFDerivAt.comp (E φ) E.symm.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, E.symm_apply_apply]
  congr 1
  ext i
  change Pi.single (M := fun _ : ι => ℝ) (e x) 1 (e i) = Pi.single (M := fun _ : ι => ℝ) x 1 i
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

/-- Pullback under a coordinate permutation preserving the underlying measure. -/
theorem isWeakGrad_comp_fieldPerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) {μ : Measure (ι → ℝ)}
    (hμ : MeasurePreserving (fun (φ : ι → ℝ) i => φ (e.symm i)) μ μ)
    {F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (h : IsWeakGrad μ F G) :
    IsWeakGrad μ (fun φ => F (fun i => φ (e.symm i)))
      (fun φ i => G (fun j => φ (e.symm j)) (e i)) := by
  let E := fieldPerm e
  let EL := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have hv : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨h.1.comp_measurePreserving hμ, fun i => (h.2.1 (e i)).comp_measurePreserving hμ, ?_⟩
  intro ψ hs hc i
  let ψ' := ψ ∘ E.symm
  have hs' : ContDiff ℝ ∞ ψ' := hs.comp EL.symm.contDiff
  have hc' : HasCompactSupport ψ' := hc.comp_homeomorph EL.symm.toHomeomorph
  obtain ⟨hF, hG, he⟩ := h.2.2 ψ' hs' hc' (e i)
  have heF : (fun φ => F φ * ((partialAt ψ' (e i) φ : ℝ) : ℂ)) ∘ E =
      fun φ => F (E φ) * ((partialAt ψ i φ : ℝ) : ℂ) := by
    funext φ
    rw [Function.comp_apply, partialAt_fieldPerm_symm e ψ (hs.differentiable (by simp))]
  have heG : (fun φ => G φ (e i) * (ψ' φ : ℂ)) ∘ E =
      fun φ => G (E φ) (e i) * (ψ φ : ℂ) := by
    funext φ
    simp only [Function.comp_apply, ψ', MeasurableEquiv.symm_apply_apply]
  simp only [← fieldPerm_apply e]
  change Integrable _ volume ∧ Integrable _ volume ∧
    ∫ φ, F (E φ) * ((partialAt ψ i φ : ℝ) : ℂ) =
      -∫ φ, G (E φ) (e i) * (ψ φ : ℂ)
  rw [← heF, ← heG]
  refine ⟨(hv.integrable_comp_emb E.measurableEmbedding).mpr hF,
    (hv.integrable_comp_emb E.measurableEmbedding).mpr hG, ?_⟩
  calc
    _ = ∫ φ, F φ * ((partialAt ψ' (e i) φ : ℝ) : ℂ) ∂volume :=
      hv.integral_comp E.measurableEmbedding _
    _ = -∫ φ, G φ (e i) * (ψ' φ : ℂ) ∂volume := he
    _ = _ := congrArg Neg.neg (hv.integral_comp E.measurableEmbedding _).symm

end Phi44.Proofs
