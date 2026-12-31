module

public import Phi44.Proofs.P1.W2.WindowCoupling
public import Phi44.Defs.P1.Continuum
import Phi44.Proofs.P1.W2.FourierTrace
import Phi44.Proofs.P1.W2.CellIntegral
import Phi44.Defs.P1.Sanity

/-! Restricting the localized lattice-field error to a cube, paper line 3368. -/

public noncomputable section

open MeasureTheory FourierTransform WithLp
open scoped ENNReal RealInnerProductSpace

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)
local notation "X" => Fin 4 → ℝ
local notation "Triple" => Field × Field × Field

private def windowedField (θ : E → ℂ) (R : ℝ) (t : Triple) (x : E) : ℂ :=
  (rescaledField R (t.1 - t.2.1) (ofLp x) : ℂ) * θ (physical (ofLp x))

private theorem integrable_windowedField {θ : E → ℂ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) (R : ℝ) (t : Triple) : Integrable (windowedField θ R t) := by
  have hs : scale ≠ 0 := by unfold scale; positivity
  let e := (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.trans
    (Homeomorph.smulOfNeZero scale⁻¹ (inv_ne_zero hs))
  let f (x : X) := (R : ℂ) * θ (e x)
  have hc' : HasCompactSupport f :=
    (hc.comp_homeomorph e).mono (f' := f) fun x hx hz => hx (by change (R : ℂ) * θ (e x) = 0; rw [show θ (e x) = 0 from hz, mul_zero])
  have hi : Integrable f := ((hθ.comp e.continuous).const_mul _).integrable_of_hasCompactSupport hc'
  obtain ⟨_, _, hfield, _⟩ := exists_cellIntegral R hi hc'
  let g (x : X) := ((t.1 - t.2.1) (fun i => ⌊R * x i⌋) : ℂ) * f x
  have hg : Integrable g := (hfield (fun y => ((t.1 - t.2.1) y : ℂ))).1
  have hp := PiLp.volume_preserving_ofLp (Fin 4)
  refine ((hp.integrable_comp_emb (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding).mpr hg).congr ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, g, f, windowedField, rescaledField, Complex.ofReal_mul]
  change ((t.1 - t.2.1) _ : ℂ) * ((R : ℂ) * θ (physical (ofLp x))) = _
  ring

private theorem fourier_windowedField (θ : E → ℂ) (R : ℝ) (t : Triple) (q : E) :
    (𝓕 (windowedField θ R t)) ((2 * Real.pi)⁻¹ • q) = localizedFourierError θ R t q := by
  rw [fourier_as_wave, localizedFourierError]
  let e := MeasurableEquiv.toLp 2 X
  have he := (PiLp.volume_preserving_ofLp (Fin 4)).symm e.symm
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hw : wave (-((2 * Real.pi)⁻¹ • q)) (e x) = wave (-q) (physical x) := by
    rw [wave, wave, ← smul_neg, inner_smul_right, physical, inner_smul_left, RCLike.conj_to_real]
    rfl
  change windowedField θ R t (e x) * wave (-((2 * Real.pi)⁻¹ • q)) (e x) = _
  rw [hw]
  simp only [windowedField, rescaledField, testWeight, Complex.ofReal_mul]
  change (R : ℂ) * ((t.1 - t.2.1) (fun i => ⌊R * x i⌋) : ℂ) * θ (physical x) * wave (-q) (physical x) = _
  ring

/-- Multiplication by a cutoff equal to one on the cube bounds the dual
cost by the full-space Fourier energy. -/
theorem rescaledDualDistSq_le_localizedFourier {Q : Set X} {s R : ℝ} {θ : E → ℂ}
    (hθ : Continuous θ) (hc : HasCompactSupport θ) (h1 : ∀ x ∈ Q, θ (physical x) = 1)
    (hInt : ∀ φ : Field, ∀ u : TestFn Q, Integrable (fun x => rescaledField R φ x * u x))
    (hDual : ∀ φ : Field, IsSobolevDualElement s (rescaledPairing R Q φ)) (t : Triple) :
    sobolevDualDistSq (rescaledDual s R Q t.1) (rescaledDual s R Q t.2.1) ≤
      ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ q, windowWeight (-s) q *
        ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2) := by
  let U := windowedField θ R t
  let D := ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 4) * ∫⁻ q, windowWeight (-s) q *
    ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2)
  change _ ≤ D
  unfold sobolevDualDistSq
  refine iSup_le fun u => ?_
  have htrace := fourierTracePairing (integrable_windowedField hθ hc R t) s u
  change ‖∫ x, U x * (u (ofLp x) : ℂ)‖ₑ ^ 2 ≤ _ at htrace
  have he :
      (∫ x, U x * (u (ofLp x) : ℂ)) =
        ((rescaledPairing R Q t.1 u - rescaledPairing R Q t.2.1 u : ℝ) : ℂ) := by
    change (∫ x : E, (fun y : X => (rescaledField R (t.1 - t.2.1) y : ℂ) *
        θ (physical y) * (u y : ℂ)) (ofLp x)) = _
    rw [(PiLp.volume_preserving_ofLp (Fin 4)).integral_comp
      (MeasurableEquiv.toLp 2 X).symm.measurableEmbedding
      (fun y : X => (rescaledField R (t.1 - t.2.1) y : ℂ) * θ (physical y) * (u y : ℂ))]
    simp only [rescaledPairing, ← integral_sub (hInt t.1 u) (hInt t.2.1 u)]
    have hi : (∫ x : X, ((rescaledField R t.1 x * u x - rescaledField R t.2.1 x * u x : ℝ) : ℂ)) =
        ((∫ x : X, rescaledField R t.1 x * u x - rescaledField R t.2.1 x * u x : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hi]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    by_cases hx : x ∈ Q
    · simp only [h1 x hx, mul_one, rescaledField, Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    · have hzero : u x = 0 := image_eq_zero_of_notMem_tsupport fun hxu =>
        hx (interior_subset (u.tsupport_subset hxu))
      simp only [hzero, Complex.ofReal_zero, mul_zero, sub_self]
  rw [he] at htrace
  have hF (q : E) :
      ‖(𝓕 (windowedField θ R t)) ((2 * Real.pi)⁻¹ • q)‖ₑ ^ 2 = ENNReal.ofReal (‖localizedFourierError θ R t q‖ ^ 2) := by
    rw [fourier_windowedField θ R t q, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [hF] at htrace
  have hu (z : ℝ) : ‖(z : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (z ^ 2) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hu] at htrace
  change ENNReal.ofReal ((evalDual (rescaledDual s R Q t.1) u -
    evalDual (rescaledDual s R Q t.2.1) u) ^ 2) / sobolevNorm s u ^ 2 ≤ D
  have hval (φ : Field) : evalDual (rescaledDual s R Q φ) u = rescaledPairing R Q φ u :=
    congrFun (rescaledDual_of_isSobolevDualElement (hDual φ)) u
  simp only [hval]
  let d := sobolevNorm s u ^ 2
  change ENNReal.ofReal _ / d ≤ D
  change ENNReal.ofReal _ ≤ D * d at htrace
  by_cases hz : d = 0
  · have hn := htrace.trans_eq (by rw [hz, mul_zero])
    rw [le_zero_iff.mp hn, ENNReal.zero_div]
    exact zero_le
  by_cases hi : d = ⊤
  · rw [hi, ENNReal.div_top]
    exact zero_le
  rw [div_eq_mul_inv]
  refine (mul_le_mul_left htrace d⁻¹).trans_eq ?_
  rw [mul_assoc, ENNReal.mul_inv_cancel hz hi, mul_one]

end Phi44.Proofs.W2
