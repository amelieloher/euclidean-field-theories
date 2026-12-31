module

public import Phi44.Proofs.S1011.Cov.SliceCoordinates
public import Phi44.Proofs.S1011.Cov.SliceIntegration
import Mathlib.MeasureTheory.Integral.Prod

/-! Localized Fourier integration using almost-everywhere line
representatives. The representing measures of the slices need not be
chosen measurably in the transverse variables. -/

namespace Phi44.Proofs

open Filter MeasureTheory Complex Set
open scoped ContDiff

private theorem isCompact_fiber (e : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ))
    {K : Set (Fin 4 → ℝ)} (hK : IsCompact K) (q : Fin 3 → ℝ) :
    IsCompact {t : ℝ | e (q, t) ∈ K} := by
  let L : Set ((Fin 3 → ℝ) × ℝ) := e.symm '' K ∩ Prod.fst ⁻¹' {q}
  have hL : IsCompact L := (hK.image e.symm.continuous).inter_right
    (isClosed_singleton.preimage continuous_fst)
  have he : Prod.snd '' L = {t : ℝ | e (q, t) ∈ K} := by
    ext t
    constructor
    · rintro ⟨⟨q', t'⟩, ⟨⟨p, hp, he⟩, hq⟩, ht⟩
      change q' = q at hq
      change t' = t at ht
      subst q'
      subst t'
      have hep := congrArg e he
      rw [e.apply_symm_apply] at hep
      change e (q, t) ∈ K
      exact hep ▸ hp
    · intro ht
      exact ⟨(q, t), ⟨⟨e (q, t), ht, e.symm_apply_apply _⟩, rfl⟩, rfl⟩
  rw [← he]
  exact hL.image continuous_snd

/-- After localization, the first and fourth support-weighted bounds come from
the amplitude and its third directional derivative. -/
public theorem covariance_fourier_piece
    (e : ((Fin 3 → ℝ) × ℝ) ≃L[ℝ] (Fin 4 → ℝ)) {K : Set (Fin 4 → ℝ)} (hK : IsCompact K)
    (x : Site) (k : ℤ) (hk : k ≠ 0) (v : (Fin 3 → ℝ) → ℝ)
    (hphase : ∀ q t, momentumDot (e (q, t)) x = v q + (k : ℝ) * t)
    {A : (Fin 4 → ℝ) → ℂ} (hA : Integrable A) {B₀ B₃ : ℝ}
    (hline : ∀ᵐ q : Fin 3 → ℝ, ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ t : ℝ, A (e (q, t)) = f t) ∧
      (∀ n : ℕ, Function.support (iteratedDeriv n f) ⊆ {t | e (q, t) ∈ K}) ∧
      (∀ t, ‖f t‖ ≤ B₀) ∧ (∀ t, ‖iteratedDeriv 3 f t‖ ≤ B₃)) :
    ‖∫ p : Fin 4 → ℝ, exp (I * (momentumDot p x : ℂ)) * A p‖ ≤
      min B₀ (B₃ / |(k : ℝ)| ^ 3) * volume.real K := by
  let F (p : Fin 4 → ℝ) := exp (I * (momentumDot p x : ℂ)) * A p
  let C := min B₀ (B₃ / |(k : ℝ)| ^ 3)
  let fK : (Fin 4 → ℝ) → ℝ := K.indicator (fun _ => 1)
  have hc : Continuous (fun p : Fin 4 → ℝ => exp (I * (momentumDot p x : ℂ))) := by
    unfold momentumDot
    fun_prop
  have hF : Integrable F := hA.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun p => by rw [mul_comm I, norm_exp_ofReal_mul_I])
  have hKi : Integrable fK := by
    apply (integrable_indicator_iff hK.measurableSet).mpr
    exact integrableOn_const hK.measure_lt_top.ne
  obtain ⟨D, hD, hchart⟩ := covariance_integral_slices e
  have hfi := (hchart F hF).1.integral_prod_left
  have hki := (hchart fK hKi).1.integral_prod_left
  have hkq (q : Fin 3 → ℝ) :
      (∫ t, fK (e (q, t))) = volume.real {t : ℝ | e (q, t) ∈ K} := by
    have hm : MeasurableSet {t : ℝ | e (q, t) ∈ K} := (isCompact_fiber e hK q).measurableSet
    have hre : (fun t => fK (e (q, t))) = {t : ℝ | e (q, t) ∈ K}.indicator (fun _ => 1) := by
      funext t
      by_cases ht : e (q, t) ∈ K
      · simp only [fK, indicator_of_mem ht, indicator_of_mem (show t ∈ {t : ℝ | e (q, t) ∈ K} from ht)]
      · simp only [fK, indicator_of_notMem ht, indicator_of_notMem (show t ∉ {t : ℝ | e (q, t) ∈ K} from ht)]
    rw [hre, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hKvol : volume.real K = D * (∫ q : Fin 3 → ℝ, ∫ t : ℝ, fK (e (q, t))) := by
    simpa only [fK, integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      using (hchart fK hKi).2
  have hpoint : ∀ᵐ q : Fin 3 → ℝ,
      ‖∫ t : ℝ, F (e (q, t))‖ ≤ C * ∫ t : ℝ, fK (e (q, t)) := by
    filter_upwards [hline] with q hq
    obtain ⟨f, hf, he, hs, h₀, h₃⟩ := hq
    have hl := covariance_compact_slice_bound k hk (isCompact_fiber e hK q) hf hs h₀ h₃
    have hre : (∫ t : ℝ, F (e (q, t))) =
        exp (I * (v q : ℂ)) * (∫ t : ℝ, exp ((k : ℂ) * I * (t : ℂ)) * f t) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [he] with t ht
      change exp (I * (momentumDot (e (q, t)) x : ℂ)) * A (e (q, t)) = _
      rw [hphase, ht]
      push_cast
      rw [mul_add, exp_add]
      ring_nf
    rw [hre, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, hkq]
    exact hl
  change ‖∫ p, F p‖ ≤ _
  rw [(hchart F hF).2, norm_smul, Real.norm_eq_abs, abs_of_pos hD]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
    (integral_mono_ae hfi.norm (hki.const_mul C) hpoint)) hD.le |>.trans_eq ?_
  rw [integral_const_mul, hKvol]
  ring

end Phi44.Proofs
