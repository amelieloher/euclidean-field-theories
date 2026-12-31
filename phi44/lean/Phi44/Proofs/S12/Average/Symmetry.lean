module

public import Phi44.Statements.Foundations.S8b.FlowDomain
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.S1314.TwoGrad.WeakDomain
import Phi44.Proofs.S1314.TwoGrad.WeakUnique
import Phi44.Proofs.S12.Exist

/-!
# Translation invariance at zero momentum

The response normalization is unchanged by translating the field.
Step 8 of Proposition 12.7 (paper line 4295) uses the resulting
equality of the unconditioned row norms.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate ContDiff

namespace Phi44.Proofs.Average

open TwoGrad

variable {L : ℕ} [NeZero L]

private abbrev shift (a : TorusSite L) (φ : TorusField L) : TorusField L := fun x => φ (x + a)

private abbrev shiftGrad (a : TorusSite L) (v : TorusField L → TorusSite L → ℂ)
    (φ : TorusField L) (x : TorusSite L) : ℂ := v (shift a φ) (x - a)

private theorem weakGrad_shift (mass g : ℝ) (a : TorusSite L)
    {f : TorusField L → ℂ} {v : TorusField L → TorusSite L → ℂ}
    (h : IsWeakGrad (torusGibbs L mass g) f v) :
    IsWeakGrad (torusGibbs L mass g) (f ∘ shift a) (shiftGrad a v) := by
  let e := (Equiv.addRight a).symm
  have hh := isWeakGrad_comp_fieldPerm e (measurePreserving_torusGibbs_shift mass g a) h
  have he : (fun φ i => v (fun j => φ (e.symm j)) (e i)) = shiftGrad a v := by
    funext φ i
    change v (fun j => φ (j + a)) ((Equiv.addRight a).symm i) =
      v (fun j => φ (j + a)) (i - a)
    simp [sub_eq_add_neg]
  rwa [he] at hh

omit [NeZero L] in
private theorem field_shift_inverse (a : TorusSite L) (φ : TorusField L) :
    shift a (shift (-a) φ) = φ := by
  funext x
  simp [shift]

private theorem integral_shift (mass g : ℝ) (a : TorusSite L) (f : TorusField L → ℂ) :
    (∫ φ, f (shift a φ) ∂torusGibbs L mass g) = ∫ φ, f φ ∂torusGibbs L mass g := by
  let e := DynExist.torusShift L a
  have he : ⇑e = shift a := by
    funext φ i
    exact DynExist.torusShift_apply L a φ i
  have hp : MeasurePreserving e (torusGibbs L mass g) (torusGibbs L mass g) := by
    rw [he]
    exact measurePreserving_torusGibbs_shift mass g a
  have hh := hp.integral_comp e.measurableEmbedding f
  change (∫ φ, f (e φ) ∂torusGibbs L mass g) = _ at hh
  rwa [he] at hh

private theorem shift_pairing (mass g : ℝ) (a : TorusSite L) (f z : TorusField L → ℂ) :
    l2Inner (torusGibbs L mass g) f (z ∘ shift a) =
      l2Inner (torusGibbs L mass g) (f ∘ shift (-a)) z := by
  unfold l2Inner
  rw [← integral_shift mass g (-a) (fun φ => conj (f φ) * (z ∘ shift a) φ)]
  simp only [Function.comp_apply, field_shift_inverse]

private theorem shift_gradient_pairing (mass g : ℝ) (a : TorusSite L)
    (v w : TorusField L → TorusSite L → ℂ) :
    l2InnerField (torusGibbs L mass g) v (shiftGrad a w) =
      l2InnerField (torusGibbs L mass g) (shiftGrad (-a) v) w := by
  unfold l2InnerField
  rw [← integral_shift mass g (-a) (fun φ => ∑ x, conj (v φ x) * shiftGrad a w φ x)]
  apply integral_congr_ae
  refine ae_of_all _ fun φ => ?_
  simp only [shiftGrad, field_shift_inverse, sub_neg_eq_add]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun x => by
    simp [sub_add_cancel])

private theorem wave_zero_shift (a : TorusSite L) : wave (0 : TorusSite L) ∘ shift a = wave 0 := by
  funext φ
  simp only [Function.comp_apply, wave, waveCoeff_zero_eq, shift]
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

private theorem response_shift (mass g : ℝ) (a : TorusSite L) {r A : ℝ}
    {Z : TorusField L → ℂ} {G : TorusField L → TorusSite L → ℂ}
    (h : IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) r A Z G) :
    IsResponse (torusGibbs L mass g) (wave 0) (waveCoeff 0) r A
      (Z ∘ shift a) (shiftGrad a G) := by
  refine ⟨h.1, weakGrad_shift mass g a h.2.1, ?_, ?_⟩
  · funext x
    unfold meanField
    have hh := congrFun h.2.2.1 (x - a)
    unfold meanField at hh
    change (∫ φ, G (shift a φ) (x - a) ∂torusGibbs L mass g) = _
    rw [integral_shift mass g a (fun φ => G φ (x - a)), hh, waveCoeff_zero_eq, waveCoeff_zero_eq]
  · intro f v hv
    rw [shift_gradient_pairing]
    have hh := h.2.2.2 (f ∘ shift (-a)) (shiftGrad (-a) v) (weakGrad_shift mass g (-a) hv)
    rw [← shift_pairing mass g a f Z, ← shift_pairing mass g a f (wave 0), wave_zero_shift] at hh
    exact hh

/-- Zero-momentum response gradients transform by translating the field and the site. -/
public theorem response_zero_grad_shift (hD : FlowDomain.Stmt) (mass g : ℝ) (hg : 0 < g)
    {A : ℝ → ℝ} {Z : ℝ → TorusField L → ℂ} {G : ℝ → TorusField L → TorusSite L → ℂ}
    (hF : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z G)
    {r : ℝ} (hr : 0 < r) (a x : TorusSite L) :
    (fun φ => G r (fun z => φ (z + a)) (x - a)) =ᵐ[torusGibbs L mass g] fun φ => G r φ x := by
  let Z' s := Z s ∘ shift a
  let G' s := shiftGrad a (G s)
  have hF' : IsResponseFamily (torusGibbs L mass g) (wave 0) (waveCoeff 0) A Z' G' :=
    fun s hs => response_shift mass g a (hF s hs)
  exact ((responseFamilyExistsUnique_of hD L mass g hg 0).2.2.2
    A A Z' Z G' G hF' hF r hr).2.2 x

end Phi44.Proofs.Average
