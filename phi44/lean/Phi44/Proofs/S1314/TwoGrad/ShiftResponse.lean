module

public import Phi44.Statements.Foundations.S12.Existence
public import Phi44.Statements.S1314.Columns
import Phi44.Proofs.S1314.Analytic.FormPermutation
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.P1.DynExist.TorusInvariance
import Phi44.Proofs.S1314.TwoGrad.WeakDomain

/-!
# Translating the zero-wave response and its corrector

The scalar response is invariant under field translations, and
its weak derivative transforms by the associated site permutation.
The corrector column relation transfers this symmetry to the
corrector used in the rare-event estimate of Step 2.
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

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

/-- The selected corrector transforms with the spatial shift
because it represents the gradient of the unique response. -/
public theorem corrector_column_shift (hExists : ResponseFamily.ExistsUnique.Stmt)
    (hBridge : CorrectorResponseBridge.Stmt) (mass g : ℝ) (hg : 0 < g) {r : ℝ} (hr : 0 < r)
    {N : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hN : IsCorrector (torusGibbs L mass g) mass g r N U) (a x : TorusSite L) :
    (fun φ => N (fun y => φ (y + a)) x) =ᵐ[torusGibbs L mass g] fun φ => N φ (x + a) := by
  let μ := torusGibbs L mass g
  obtain ⟨A, Z, G, hF⟩ := (hExists L mass g hg 0).2.2.1
  let Z' (s : ℝ) := Z s ∘ shift a
  let G' (s : ℝ) := shiftGrad a (G s)
  have hF' : IsResponseFamily μ (wave 0) (waveCoeff 0) A Z' G' :=
    fun s hs => response_shift mass g a (hF s hs)
  have hEq := ((hExists L mass g hg 0).2.2.2 A A Z' Z G' G hF' hF r hr).2.2 (x + a)
  have hcol := hBridge L mass g hg r hr (A r) (Z r) (G r) (hF r hr) N U hN
  have h₁ := (hcol.2 (x + a)).1
  have h₂ := (measurePreserving_torusGibbs_shift mass g a).quasiMeasurePreserving.ae
    ((hcol.2 x).1)
  have hc : ((r ^ 2 * A r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le hcol.1).ne'
  filter_upwards [hEq, h₁, h₂] with φ hEq h₁ h₂
  apply mul_left_cancel₀ hc
  rw [← h₂, ← h₁]
  congr 1
  change G r (shift a φ) ((x + a) - a) = _ at hEq
  simpa only [add_sub_cancel_right] using hEq

end Phi44.Proofs.TwoGrad
