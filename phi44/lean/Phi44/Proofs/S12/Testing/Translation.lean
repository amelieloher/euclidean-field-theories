module

public import Phi44.Defs.S12.Tuned
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translation of weak gradients and form pairings for the full generator
test at paper lines 4341–4345. -/

open MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.S12Testing

private abbrev permutation {ι : Type*} (e : Equiv.Perm ι) : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) e

private theorem permutation_apply {ι : Type*} (e : Equiv.Perm ι) (φ : ι → ℝ) (i : ι) :
    permutation e φ i = φ (e.symm i) := by
  simpa only [e.apply_symm_apply] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) φ (e.symm i)

private theorem partialAt_permutation_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
    (ψ : (ι → ℝ) → ℝ) (hd : Differentiable ℝ ψ) (x : ι) (φ : ι → ℝ) :
    partialAt (ψ ∘ (permutation e).symm) (e x) (permutation e φ) = partialAt ψ x φ := by
  let E := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ι => ℝ) e
  have he : ⇑E = permutation e := rfl
  have hes : ⇑E.symm = (permutation e).symm := rfl
  rw [← he, ← hes]
  unfold partialAt
  have h := (hd (E.symm (E φ))).hasFDerivAt.comp (E φ) E.symm.hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, E.symm_apply_apply]
  congr 1
  ext i
  change Pi.single (M := fun _ : ι => ℝ) (e x) 1 (e i) = Pi.single (M := fun _ : ι => ℝ) x 1 i
  simp only [Pi.single_apply, Equiv.apply_eq_iff_eq]

/-- Pullback under a coordinate permutation preserving the underlying measure. -/
private theorem isWeakGrad_comp_permutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Equiv.Perm ι) {μ : Measure (ι → ℝ)}
    (hμ : MeasurePreserving (fun (φ : ι → ℝ) i => φ (e.symm i)) μ μ)
    {F : (ι → ℝ) → ℂ} {G : (ι → ℝ) → ι → ℂ} (h : IsWeakGrad μ F G) :
    IsWeakGrad μ (fun φ => F (fun i => φ (e.symm i)))
      (fun φ i => G (fun j => φ (e.symm j)) (e i)) := by
  let E := permutation e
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
    rw [Function.comp_apply, partialAt_permutation_symm e ψ (hs.differentiable (by simp))]
  have heG : (fun φ => G φ (e i) * (ψ' φ : ℂ)) ∘ E =
      fun φ => G (E φ) (e i) * (ψ φ : ℂ) := by
    funext φ
    simp only [Function.comp_apply, ψ', MeasurableEquiv.symm_apply_apply]
  simp only [← permutation_apply e]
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

variable {N : ℕ} [NeZero N] {H : TorusField N → ℝ}

public abbrev shiftField (a : TorusSite N) (φ : TorusField N) : TorusField N :=
  fun x => φ (x + a)

public abbrev shiftVector (a : TorusSite N) (v : TorusField N → TorusSite N → ℂ)
    (φ : TorusField N) (x : TorusSite N) : ℂ := v (shiftField a φ) (x - a)

omit [NeZero N] in
public theorem shiftField_cancel (a : TorusSite N) (φ : TorusField N) :
    shiftField a (shiftField (-a) φ) = φ := by
  funext x
  simp [shiftField]

omit [NeZero N] in
private theorem permutation_shift (a : TorusSite N) :
    ⇑(permutation (Equiv.addRight a).symm) = shiftField a := by
  funext φ i
  rw [permutation_apply]
  rfl

/-- Translation invariance of the energy gives translation invariance of its Gibbs law. -/
public theorem shift_preserving
    (hH : ∀ a φ, H (shiftField a φ) = H φ) (a : TorusSite N) :
    MeasurePreserving (shiftField a) (gibbsLaw H) (gibbsLaw H) := by
  let e := permutation (Equiv.addRight a).symm
  have he : ⇑e = shiftField a := permutation_shift a
  rw [← he]
  have hpres : MeasurePreserving e volume volume := volume_measurePreserving_piCongrLeft _ _
  refine ⟨e.measurable, Measure.ext_of_lintegral _ fun F _ => ?_⟩
  rw [e.measurableEmbedding.lintegral_map]
  simp only [gibbsLaw, lintegral_tilted]
  simpa only [he, hH] using
    hpres.lintegral_comp_emb e.measurableEmbedding
      (fun φ => ENNReal.ofReal (Real.exp (-H φ) /
        ∫ ψ, Real.exp (-H ψ)) * F φ)

public theorem weakGrad_shift (hH : ∀ a φ, H (shiftField a φ) = H φ) (a : TorusSite N)
    {f : TorusField N → ℂ} {v : TorusField N → TorusSite N → ℂ}
    (h : IsWeakGrad (gibbsLaw H) f v) :
    IsWeakGrad (gibbsLaw H) (f ∘ shiftField a) (shiftVector a v) := by
  let e := (Equiv.addRight a).symm
  have hh := isWeakGrad_comp_permutation e (shift_preserving hH a) h
  have he : (fun φ i => v (fun j => φ (e.symm j)) (e i)) = shiftVector a v := by
    funext φ i
    change v (fun j => φ (j + a)) ((Equiv.addRight a).symm i) =
      v (fun j => φ (j + a)) (i - a)
    simp [sub_eq_add_neg]
  rwa [he] at hh

public theorem integral_shift (hH : ∀ a φ, H (shiftField a φ) = H φ)
    (a : TorusSite N) (f : TorusField N → ℂ) :
    (∫ φ, f (shiftField a φ) ∂gibbsLaw H) = ∫ φ, f φ ∂gibbsLaw H := by
  let e := permutation (Equiv.addRight a).symm
  have he : ⇑e = shiftField a := permutation_shift a
  have hp : MeasurePreserving e (gibbsLaw H) (gibbsLaw H) := he.symm ▸ shift_preserving hH a
  simpa only [he, Function.comp_apply] using hp.integral_comp e.measurableEmbedding f

public theorem shift_pairing (hH : ∀ a φ, H (shiftField a φ) = H φ)
    (a : TorusSite N) (f z : TorusField N → ℂ) :
    l2Inner (gibbsLaw H) f (z ∘ shiftField a) =
      l2Inner (gibbsLaw H) (f ∘ shiftField (-a)) z := by
  unfold l2Inner
  rw [← integral_shift hH (-a) (fun φ => conj (f φ) * (z ∘ shiftField a) φ)]
  simp only [Function.comp_apply, shiftField_cancel]

public theorem shift_gradient_pairing (hH : ∀ a φ, H (shiftField a φ) = H φ)
    (a : TorusSite N) (v w : TorusField N → TorusSite N → ℂ) :
    l2InnerField (gibbsLaw H) v (shiftVector a w) =
      l2InnerField (gibbsLaw H) (shiftVector (-a) v) w := by
  unfold l2InnerField
  rw [← integral_shift hH (-a) (fun φ => ∑ x, conj (v φ x) * shiftVector a w φ x)]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  simp only [shiftVector, shiftField_cancel, sub_neg_eq_add]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => by
    simp [sub_add_cancel])

end Phi44.Proofs.S12Testing
