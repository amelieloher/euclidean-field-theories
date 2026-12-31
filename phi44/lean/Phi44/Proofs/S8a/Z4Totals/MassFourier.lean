module

public import Phi44.Defs.S8a.StepObjectsZ4
public import Phi44.Proofs.S8a.Z4Totals.ClearedMass
import Phi44.Proofs.S8a.Z4Totals.LocalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The mass derivative as a Fourier integral on an open stiffness neighborhood

The cleared precision symbol is smooth near the real momentum box. Its
mass derivative can be passed under the integral at positive or zero mass
before restricting stiffness to the interval of the lemma.
-/

open Filter MeasureTheory Complex
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Totals

private theorem ae_box : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
    q ∈ momentumBox ∧ q ≠ 0 := by
  have h : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)), q ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  have hc : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc
  have hh : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, q ∈ momentumBox :=
    self_mem_ae_restrict hc.measurableSet
  exact hh.and (ae_restrict_of_ae h)

private theorem cbox : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc

public theorem mass_integral_local {b : ℕ} [NeZero b] (ho : Odd b) (m : ℕ) {u t δ : ℝ}
    (hu : 0 < u) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hN : ∀ v ∈ Set.Icc (t - δ) (t + δ), ∀ q ∈ momentumBox,
      clearedDenominator b m u v (fun j => (q j : ℂ)) ≠ 0) (x : Site) :
    refInvDerivTZ4 b m u t x =
      (2 * Real.pi)⁻¹ ^ 4 * (∫ q in momentumBox,
        ((Real.cos (∑ j, q j * (x j : ℝ)) : ℝ) : ℂ) *
          clearedMassSymbol b m u t (fun j => (q j : ℂ))).re := by
  let γ (q : Fin 4 → ℝ) : Fin 4 → ℂ := fun j => q j
  let w (q : Fin 4 → ℝ) : ℂ := (Real.cos (∑ j, q j * (x j : ℝ)) : ℝ)
  let F (p : ℝ × (Fin 4 → ℂ)) := clearedNumerator b m u p.1 p.2 / clearedDenominator b m u p.1 p.2
  let U := {p : ℝ × (Fin 4 → ℂ) | clearedDenominator b m u p.1 p.2 ≠ 0}
  let Q := γ '' momentumBox
  let N := (2 * Real.pi)⁻¹ ^ 4
  let f (v : ℝ) := N * (∫ q in momentumBox, w q * F (v, γ q)).re
  have hγ : Continuous γ := continuous_pi fun j => continuous_ofReal.comp (continuous_apply j)
  have hw : Continuous w := by unfold w; fun_prop
  have hQ : IsCompact Q := cbox.image hγ
  have hB : Set.Icc (t - δ) (t + δ) ×ˢ Q ⊆ U := by
    rintro ⟨v, _⟩ ⟨hv, q, hq, rfl⟩
    exact hN v hv q hq
  let g (p : ℝ × (Fin 4 → ℂ)) : (ℝ × ℝ) × (Fin 4 → ℂ) := ((u, p.1), p.2)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hU : IsOpen U := isOpen_ne_fun ((clearedDenominator_smooth b m).continuous.comp hg.continuous) continuous_const
  have hF : ContDiffOn ℝ 1 F U := fun p hp =>
    ((clearedPrecision_smooth b m (g p) hp).comp p hg.contDiffAt).contDiffWithinAt
  obtain ⟨_, _, hi⟩ := compact_parameter_integral hU hF hQ hB
  have hti : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hwbd (q : Fin 4 → ℝ) (_ : q ∈ momentumBox) : ‖w q‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  obtain ⟨hI, hD, _⟩ := hi γ w t hti hγ.continuousOn (fun q hq => ⟨q, hq, rfl⟩) hw.continuousOn 1 hwbd
  have hd : HasDerivAt f (N * (∫ q in momentumBox, w q * fderiv ℝ F (t, γ q) (1, 0)).re) t :=
    (reCLM.hasFDerivAt.comp_hasDerivAt t hD).const_mul N
  have hmass (q : Fin 4 → ℝ) (hq : q ∈ momentumBox) (hq0 : q ≠ 0) :
      (fderiv ℝ F (t, γ q) (1, 0)).re = (clearedMassSymbol b m u t (γ q)).re := by
    have hp : (t, γ q) ∈ U := hN t ⟨hti.1.le, hti.2.le⟩ q hq
    have H := (hF.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide)
    have hline : HasDerivAt (fun v : ℝ => (v, γ q)) ((1 : ℝ), (0 : Fin 4 → ℂ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const _ _)
    have H₁ := reCLM.hasFDerivAt.comp_hasDerivAt t (H.hasFDerivAt.comp_hasDerivAt t hline)
    have H₂ := cleared_precision_mass_deriv ho m hu ht hq hq0
    have he : (fun v => (F (v, γ q)).re) =ᶠ[𝓝[Set.Ici 0] t] (fun v => (refSymbol b m u v q)⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact cleared_precision_real ho m hu hv hq hq0
    have H₁' := H₁.hasDerivWithinAt.congr_of_eventuallyEq he.symm (he.eq_of_nhdsWithin ht).symm
    have huniq := uniqueDiffOn_Ici (0 : ℝ) t ht
    exact (H₁'.derivWithin huniq).symm.trans (H₂.hasDerivWithinAt.derivWithin huniq)
  have hG : IntegrableOn (fun q => w q * clearedMassSymbol b m u t (γ q)) momentumBox := by
    have HH : ContinuousOn (fun q => clearedMassSymbol b m u t (γ q)) momentumBox := by
      intro q hq
      have hh := (clearedMass_smooth b m ((u, t), γ q) (hN t ⟨hti.1.le, hti.2.le⟩ q hq)).continuousAt
      have hmap : ContinuousAt (fun p => ((u, t), γ p)) q :=
        continuousAt_const.prodMk hγ.continuousAt
      have HH : ContinuousAt
          ((fun p : (ℝ × ℝ) × (Fin 4 → ℂ) => clearedMassSymbol b m p.1.1 p.1.2 p.2) ∘
            fun p => ((u, t), γ p)) q :=
        ContinuousAt.comp (f := fun p => ((u, t), γ p))
          (g := fun p : (ℝ × ℝ) × (Fin 4 → ℂ) => clearedMassSymbol b m p.1.1 p.1.2 p.2) hh hmap
      exact HH.continuousWithinAt
    exact (hw.continuousOn.mul HH).integrableOn_compact cbox
  have hderiv_eq :
      (∫ q in momentumBox, w q * fderiv ℝ F (t, γ q) (1, 0)).re =
        (∫ q in momentumBox, w q * clearedMassSymbol b m u t (γ q)).re := by
    change RCLike.re (∫ q in momentumBox, w q * fderiv ℝ F (t, γ q) (1, 0)) =
      RCLike.re (∫ q in momentumBox, w q * clearedMassSymbol b m u t (γ q))
    rw [← integral_re hI, ← integral_re hG]
    apply integral_congr_ae
    filter_upwards [ae_box] with q ⟨hq, hq0⟩
    change (w q * fderiv ℝ F (t, γ q) (1, 0)).re = (w q * clearedMassSymbol b m u t (γ q)).re
    dsimp only [w]
    rw [re_ofReal_mul, re_ofReal_mul, hmass q hq hq0]
  have hEq (v : ℝ) (hv : v ∈ Set.Icc (t - δ) (t + δ)) (hv₀ : 0 ≤ v) : f v = refInvZ4 b m u v x := by
    have hC : ContinuousOn (fun q => F (v, γ q)) momentumBox :=
      hF.continuousOn.comp (continuousOn_const.prodMk hγ.continuousOn) (fun q hq => hN v hv q hq)
    have hI' : IntegrableOn (fun q => w q * F (v, γ q)) momentumBox :=
      (hw.continuousOn.mul hC).integrableOn_compact cbox
    change N * RCLike.re (∫ q in momentumBox, w q * F (v, γ q)) = refInvZ4 b m u v x
    rw [← integral_re hI', refInvZ4]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_box] with q ⟨hq, hq0⟩
    change (w q * F (v, γ q)).re = _
    dsimp only [w]
    rw [re_ofReal_mul, cleared_precision_real ho m hu hv₀ hq hq0, mul_comm]
  have hEq' : f =ᶠ[𝓝[Set.Ici 0] t] (fun v => refInvZ4 b m u v x) := by
    have hh : ∀ᶠ v in 𝓝 t, v ∈ Set.Icc (t - δ) (t + δ) := Icc_mem_nhds hti.1 hti.2
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv h0
    exact hEq v hv h0
  rw [hderiv_eq] at hd
  have H := hd.hasDerivWithinAt.congr_of_eventuallyEq hEq'.symm (hEq t ⟨hti.1.le, hti.2.le⟩ ht).symm
  exact H.derivWithin (uniqueDiffOn_Ici 0 t ht)

end Phi44.Proofs.Z4Totals
