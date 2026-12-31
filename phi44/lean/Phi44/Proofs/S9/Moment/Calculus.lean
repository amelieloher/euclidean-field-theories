module

public import Phi44.Defs.S9.FiniteVolume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Coordinate integration by parts and the finite mass tilt of Lemma 9.1. -/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.Moment

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The product-coordinate argument is ported from an earlier formalization's
-- Gibbs/IntegrationByParts.lean.
private theorem integral_coordinate_derivative
    (i : ι) {F D : (ι → ℝ) → ℝ}
    (hF : Integrable F) (hD : Integrable D)
    (hder : ∀ z, HasDerivAt (fun t => F (Function.update z i t)) (D z) (z i)) :
    ∫ z, D z = 0 := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i)
  let : Fintype {j : ι // j = i} := Subtype.fintype (· = i)
  let : Unique {j : ι // j = i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.property⟩
  let u := MeasurableEquiv.funUnique {j : ι // j = i} ℝ
  have he : MeasurePreserving e := volume_preserving_piEquivPiSubtypeProd _ _
  have hu : MeasurePreserving u := by
    convert (volume_preserving_funUnique {j : ι // j = i} ℝ) using 1
    congr 2
    exact Subsingleton.elim _ _
  let f := F ∘ e.symm
  let d := D ∘ e.symm
  have hf : Integrable f := (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
  have hd : Integrable d := (he.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hD
  rw [← (he.symm e).integral_comp' D]
  change ∫ z, d z ∂(volume.prod volume) = 0
  rw [integral_prod_symm d hd]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf.prod_left_ae, hd.prod_left_ae] with η hηF hηD
  change (∫ τ, d (τ, η)) = 0
  rw [← (hu.symm u).integral_comp' (fun τ => d (τ, η))]
  apply integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun t => f (u.symm t, η))
  · intro t
    let z := e.symm (u.symm t, η)
    have hi : z i = t := by simp [z, e, u]
    have hupdate (s : ℝ) : Function.update z i s = e.symm (u.symm s, η) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [e, u]
      · simp [z, e, u, hj]
    change HasDerivAt (fun s => F (e.symm (u.symm s, η))) (D z) t
    have ht := hder z
    simp only [hupdate, hi] at ht
    exact ht
  · exact (hu.symm u).integrable_comp_emb u.symm.measurableEmbedding |>.2 hηD
  · exact (hu.symm u).integrable_comp_emb u.symm.measurableEmbedding |>.2 hηF

theorem integral_coordinate_force {H Q : (ι → ℝ) → ℝ} (i : ι)
    (hH : Measurable H)
    (hprob : IsProbabilityMeasure (volume.tilted fun z => -H z))
    (hi : Integrable (fun z => z i) (volume.tilted fun z => -H z))
    (hQ : Integrable Q (volume.tilted fun z => -H z))
    (hder : ∀ z, ∃ d, Q z = z i * d ∧
      HasDerivAt (fun t => H (Function.update z i t)) d (z i)) :
    ∫ z, Q z ∂(volume.tilted fun z => -H z) = 1 := by
  let r (z : ι → ℝ) := Real.exp (-H z) / ∫ w, Real.exp (-H w)
  let μ : Measure (ι → ℝ) := volume.tilted fun z => -H z
  let : IsProbabilityMeasure μ := hprob
  have : IsFiniteMeasure (volume.withDensity fun z => ENNReal.ofReal (r z)) :=
    ⟨hprob.measure_univ.symm ▸ ENNReal.one_lt_top⟩
  have hr : Measurable fun z => ENNReal.ofReal (r z) :=
    ((Real.measurable_exp.comp hH.neg).div_const _).ennreal_ofReal
  have hfin : ∀ᵐ z ∂volume, ENNReal.ofReal (r z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hr0 (z : ι → ℝ) : 0 ≤ r z :=
    div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le)
  have heq : ∫ z, (1 - Q z) ∂μ = 0 := by
    change ∫ z, (1 - Q z) ∂volume.withDensity (fun z => ENNReal.ofReal (r z)) = 0
    rw [integral_withDensity_eq_integral_toReal_smul hr hfin]
    simp only [ENNReal.toReal_ofReal (hr0 _), smul_eq_mul]
    apply integral_coordinate_derivative i (F := fun z => r z * z i)
    · simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hr0 _)] using
        (integrable_withDensity_iff_integrable_smul' hr hfin).1 hi
    · simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hr0 _), Pi.sub_apply] using
        (integrable_withDensity_iff_integrable_smul' hr hfin).1
          ((integrable_const (1 : ℝ)).sub hQ)
    · intro z
      obtain ⟨d, hd, hdz⟩ := hder z
      simp only [hd]
      have h := (hdz.neg.exp.div_const (∫ w, Real.exp (-H w))).fun_mul
        (hasDerivAt_id' (z i))
      simp only [Pi.neg_apply, mul_one] at h
      rw [show (fun t => r (Function.update z i t) * Function.update z i t i) =
        (fun t => Real.exp (-H (Function.update z i t)) / (∫ w, Real.exp (-H w)) * t) by
          funext t; simp only [r, Function.update_self]]
      exact h.congr_deriv (by simp only [r, Function.update_eq_self]; ring)
  rw [integral_sub (integrable_const _) hQ, integral_const, probReal_univ, one_smul,
    sub_eq_zero] at heq
  exact heq.symm

theorem tilted_eq_inv_smul {α : Type} [MeasurableSpace α] {μ : Measure α}
    {H : α → ℝ} (hi : Integrable (fun z => Real.exp (-H z)) μ)
    (hpos : 0 < ∫ z, Real.exp (-H z) ∂μ) :
    μ.tilted (fun z => -H z) =
      (∫⁻ z, ENNReal.ofReal (Real.exp (-H z)) ∂μ)⁻¹ •
        μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-H z))) := by
  ext s hs
  rw [tilted_apply' _ _ hs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← lintegral_const_mul'' _ hi.aemeasurable.restrict.ennreal_ofReal]
  congr 1
  funext z
  rw [ENNReal.ofReal_div_of_pos hpos, div_eq_mul_inv, mul_comm]

theorem exp_sum_le_of_lowered {α : Type} [MeasurableSpace α] {μ : Measure α}
    {H K S : α → ℝ} (hK : ∀ z, -K z = -H z + S z)
    (hS : Measurable S) (hS0 : ∀ z, 0 ≤ S z)
    (hμ : IsProbabilityMeasure (μ.tilted fun z => -H z))
    (hν : IsProbabilityMeasure (μ.tilted fun z => -K z))
    (hSi : Integrable S (μ.tilted fun z => -K z))
    {B : ℝ} (hB : (∫ z, S z ∂(μ.tilted fun z => -K z)) ≤ B) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (S z)) ∂(μ.tilted fun z => -H z) ≤
      ENNReal.ofReal (Real.exp B) := by
  let ν := μ.tilted fun z => -K z
  let : IsProbabilityMeasure ν := hν
  have hHi : Integrable (fun z => Real.exp (-H z)) μ := by
    by_contra hn
    have hz := hμ.measure_univ
    rw [tilted_of_not_integrable hn ] at hz
    simp at hz
  have hKi : Integrable (fun z => Real.exp (-K z)) μ := by
    by_contra hn
    have hz := hν.measure_univ
    rw [tilted_of_not_integrable hn ] at hz
    simp at hz
  have : NeZero μ := ⟨fun hz => by
    have hc := hμ.measure_univ
    rw [hz, tilted_zero_measure ] at hc
    simp at hc⟩
  let Z := ∫ z, Real.exp (-H z) ∂μ
  let W := ∫ z, Real.exp (-K z) ∂μ
  have hZ : 0 < Z := integral_exp_pos hHi
  have hW : 0 < W := integral_exp_pos hKi
  have hw (z : α) : Real.exp (-H z) * Real.exp (S z) = Real.exp (-K z) := by
    rw [← Real.exp_add, hK]
  have hw' (z : α) : Real.exp (-K z) / W * Real.exp (-S z) = Real.exp (-H z) / W := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, hK, add_neg_cancel_right]
  have hdown : (∫ z, Real.exp (-S z) ∂ν) = Z / W := by
    rw [integral_tilted]
    change (∫ z, Real.exp (-K z) / W * Real.exp (-S z) ∂μ) = Z / W
    simp_rw [hw']
    exact integral_div _ _
  let M := ∫ z, S z ∂ν
  have hleft : Integrable (fun z => Real.exp (-M) * (1 + M - S z)) ν :=
    ((integrable_const _).sub hSi).const_mul _
  have hright : Integrable (fun z => Real.exp (-S z)) ν := by
    refine (integrable_const (1 : ℝ)).mono' (Real.measurable_exp.comp hS.neg).aestronglyMeasurable ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hS0 z))
  have hj := integral_mono hleft hright fun z => calc
    Real.exp (-M) * (1 + M - S z) ≤ Real.exp (-M) * Real.exp (M - S z) :=
      mul_le_mul_of_nonneg_left
        (by convert Real.add_one_le_exp (M - S z) using 1; ring) (Real.exp_pos _).le
    _ = Real.exp (-S z) := by rw [← Real.exp_add]; congr 1; ring
  rw [integral_const_mul, integral_sub (integrable_const _) hSi, integral_const,
    probReal_univ, one_smul, show (∫ z, S z ∂ν) = M from rfl, add_sub_cancel_right,
    mul_one, hdown] at hj
  have hratio : W / Z ≤ Real.exp B := by
    apply (div_le_iff₀ hZ).2
    have h := (le_div_iff₀ hW).1 hj
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos M).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hB) hZ.le)
  rw [lintegral_tilted]
  have hpoint (z : α) : ENNReal.ofReal (Real.exp (-H z) / Z) *
      ENNReal.ofReal (Real.exp (S z)) = ENNReal.ofReal (Real.exp (-K z)) / ENNReal.ofReal Z := by
    rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le hZ.le),
      div_mul_eq_mul_div, hw, ENNReal.ofReal_div_of_pos hZ]
  change (∫⁻ z, ENNReal.ofReal (Real.exp (-H z) / Z) * ENNReal.ofReal (Real.exp (S z)) ∂μ) ≤ _
  simp_rw [hpoint, div_eq_mul_inv]
  rw [lintegral_mul_const'' _ hKi.aemeasurable.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hZ]
  exact ENNReal.ofReal_le_ofReal hratio

end Phi44.Proofs.Moment
