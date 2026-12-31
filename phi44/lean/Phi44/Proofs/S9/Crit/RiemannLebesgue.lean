module

public import Phi44.Defs.S1011.Spectral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Instances.Int

/-! Riemann–Lebesgue on the Brillouin zone, used in paper line 2896. -/

open Filter MeasureTheory Set Topology
open scoped FourierTransform RealInnerProductSpace

namespace Phi44.Proofs

/-- An integrable momentum density has vanishing lattice Fourier coefficients at infinity. -/
public theorem critical_fourier_decay {G : (Fin 4 → ℝ) → ℝ} (hG : IntegrableOn G brillouinZone) :
    (∀ x : Site, IntegrableOn (fun p => Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (G p : ℂ))
      brillouinZone) ∧
    Tendsto (fun x : Site => ∫ p in brillouinZone,
      Complex.exp (Complex.I * (momentumDot p x : ℂ)) * (G p : ℂ)) cofinite (𝓝 0) := by
  let V := EuclideanSpace ℝ (Fin 4)
  have hz : MeasurableSet brillouinZone := measurableSet_Icc
  have he (x : Site) : Continuous (fun p => Complex.exp (Complex.I * (momentumDot p x : ℂ))) := by
    unfold momentumDot
    fun_prop
  refine ⟨fun x => ?_, ?_⟩
  · apply hG.ofReal.bdd_mul (he x).aestronglyMeasurable (c := 1)
    exact ae_of_all _ fun p => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let f (p : Fin 4 → ℝ) : ℂ := brillouinZone.indicator (fun p => (G p : ℂ)) p
  let e : V ≃ᵐ (Fin 4 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm
  let i (x : Site) : Fin 4 → ℝ := fun k => (x k : ℝ)
  let d : ℝ := -(2 * Real.pi)⁻¹
  let j (x : Site) : V := d • WithLp.toLp 2 (i x)
  have hi : IsClosedEmbedding i := Topology.IsClosedEmbedding.piMap fun _ => Int.isClosedEmbedding_coe_real
  have hi' : Tendsto i cofinite (cocompact (Fin 4 → ℝ)) := by
    simpa only [cocompact_eq_cofinite] using hi.tendsto_cocompact
  have hd : d ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hj : Tendsto j cofinite (cocompact V) :=
    ((Homeomorph.smulOfNeZero d hd : V ≃ₜ V).toCocompactMap.cocompact_tendsto').comp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toHomeomorph.toCocompactMap.cocompact_tendsto').comp hi')
  have ht := (tendsto_integral_exp_inner_smul_cocompact (fun v : V => f (e v))).comp hj
  refine ht.congr (fun x => ?_)
  have hpres : MeasurePreserving e volume volume := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _
  have hphase (p : Fin 4 → ℝ) :
      2 * Real.pi * (-⟪e.symm p, j x⟫) = momentumDot p x := by
    rw [show j x = d • WithLp.toLp 2 (i x) from rfl, real_inner_smul_right]
    change 2 * Real.pi * (-(d * ⟪WithLp.toLp 2 p, WithLp.toLp 2 (i x)⟫)) = _
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, i, momentumDot]
    have hs : (∑ k : Fin 4, (x k : ℝ) * p k) = ∑ k, p k * (x k : ℝ) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hs]
    dsimp only [d]
    field_simp [Real.pi_ne_zero]
  change (∫ v : V, 𝐞 (-⟪v, j x⟫) • f (e v)) = _
  calc
    _ = ∫ p : Fin 4 → ℝ, 𝐞 (-⟪e.symm p, j x⟫) • f p := by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
        hpres.integral_comp' (fun p => 𝐞 (-⟪e.symm p, j x⟫) • f p)
    _ = _ := by
      simp only [Circle.smul_def, Real.fourierChar_apply, hphase, smul_eq_mul, mul_comm _ Complex.I, f]
      rw [← integral_indicator hz]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by
        dsimp only
        by_cases hp : p ∈ brillouinZone
        · simp only [indicator_of_mem hp]
        · simp only [indicator_of_notMem hp, mul_zero]

end Phi44.Proofs
