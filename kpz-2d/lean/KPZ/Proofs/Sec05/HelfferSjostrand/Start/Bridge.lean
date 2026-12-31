module

public import KPZ.Defs.Flow
public import KPZ.Proofs.Foundations.Flow.Weak.BridgeStep
import KPZ.Proofs.Foundations.Flow.Weak.Gaussian
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Profile.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The translated Feynman–Kac integral

Translate both bridge endpoints in (8.4), expressing the solution of (2.2)
as an average over a path law that is independent of the evaluation point.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace KPZ.Foundations.SmoothStart

open KPZ.Foundations

variable {l : ℝ≥0∞} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace l → Ω → ℝ}

private theorem lintegral_startPath {τ : ℝ} (hτ : 0 < τ) (s : ℝ) (x : Plane)
    {G : Plane × Path → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ y, ENNReal.ofReal (heatKernel τ (x - y)) *
      ∫⁻ X, G (y, X) ∂bridge s (s + τ) y x) =
    ∫⁻ p, G (x + Real.sqrt τ • p.1, flowStepPath s τ x p) ∂flowStepLaw := by
  let f (z : Plane) := x + Real.sqrt τ • z
  have hfc : Continuous f := continuous_const.add (continuous_id.const_smul (Real.sqrt τ))
  have hf : Measurable f := hfc.measurable
  let F (z : Plane × C(unitInterval, Plane)) := G (z.1, bridgePath s (s + τ) z.1 x z.2)
  have hF : Measurable F :=
    hG.comp (measurable_fst.prodMk ((Measurability.measurable_bridgePath s (s + τ)).comp
      ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))
  have he (y : Plane) :
      (∫⁻ X, G (y, X) ∂bridge s (s + τ) y x) = ∫⁻ b, F (y, b) ∂KPZ.stdBridge := by
    have hm : Measurable (fun X => G (y, X)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    have hc : Measurable (fun b : C(unitInterval, Plane) => ((y, x), b)) :=
      measurable_const.prodMk measurable_id
    have hbridge : Measurable (bridgePath s (s + τ) y x) :=
      (Measurability.measurable_bridgePath s (s + τ)).comp hc
    rw [bridge]
    exact lintegral_map hm hbridge
  simp only [he]
  have hheat : Measurable (fun y : Plane => ENNReal.ofReal (heatKernel τ (x - y))) := by
    unfold heatKernel
    fun_prop
  have hm : Measurable (fun y => ∫⁻ b, F (y, b) ∂KPZ.stdBridge) := hF.lintegral_prod_right'
  calc
    _ = ∫⁻ y, (∫⁻ b, F (y, b) ∂KPZ.stdBridge) ∂volume.withDensity
        (fun y => ENNReal.ofReal (heatKernel τ (x - y))) := by
      simpa only [Pi.mul_apply] using (lintegral_withDensity_eq_lintegral_mul volume hheat hm).symm
    _ = ∫⁻ z, ∫⁻ b, F (f z, b) ∂KPZ.stdBridge ∂stdGaussian Plane := by
      rw [← flowWeak_gaussian_start hτ x]
      exact lintegral_map hm hf
    _ = _ := by
      unfold flowStepLaw
      have hmap := hF.comp ((hf.comp measurable_fst).prodMk measurable_snd)
      exact (lintegral_prod _ hmap.aemeasurable).symm

/-- The solution of (2.2) on `[s, s + τ]` is the logarithm of the mass in (8.4), written with a
Gaussian start and a standard bridge whose law does not depend on the evaluation point. -/
public theorem evolve_translated (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hl : 0 < l) (hξ : IsWhiteNoise l ξ P) (s : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (h : Height) (x : Plane) (ω : Ω) :
    evolve η d v ξ s (s + τ) h ω x =
      Real.log (∫⁻ p, ENNReal.ofReal (weight η d v ξ (Icc s (s + τ))
        (flowStepPath s τ x p) ω * Real.exp (h (x + Real.sqrt τ • p.1))) ∂flowStepLaw).toReal := by
  rw [evolve, ite_eq_left (lt_add_of_pos_right _ hτ)]
  let F (X : Path) := ENNReal.ofReal (weight η d v ξ (Icc s (s + τ)) X ω)
  have hp : Continuous (pathProfile η d v l (Icc s (s + τ))) :=
    Profile.continuous_profile η hd hv hl measurableSet_Icc isCompact_Icc.measure_lt_top
  have hξp : Measurable (fun X : Path => ξ (pathProfile η d v l (Icc s (s + τ)) X) ω) :=
    hξ.measurable_uncurry.comp (hp.measurable.prodMk measurable_const)
  have hf : Measurable F := (Real.continuous_exp.measurable.comp (hξp.sub_const _)).ennreal_ofReal
  let G (p : Plane × Path) := F p.2 * ENNReal.ofReal (Real.exp (h p.1))
  have hg : Measurable G :=
    (hf.comp measurable_snd).mul ((Real.continuous_exp.measurable.comp
      (h.continuous.measurable.comp measurable_fst)).ennreal_ofReal)
  have he := lintegral_startPath hτ s x hg
  congr 2
  simp only [transitionKernel, inter_self, show s + τ - s = τ by ring]
  calc
    _ = ∫⁻ y, ENNReal.ofReal (heatKernel τ (x - y)) * ∫⁻ X, G (y, X) ∂bridge s (s + τ) y x := by
      apply lintegral_congr
      intro y
      simp only [G, lintegral_mul_const _ hf, mul_assoc, F]
    _ = _ := by
      rw [he]
      apply lintegral_congr
      intro p
      have hw : 0 ≤ weight η d v ξ (Icc s (s + τ)) (flowStepPath s τ x p) ω :=
        (Real.exp_pos _).le
      simpa only [F, G] using (ENNReal.ofReal_mul hw).symm

end KPZ.Foundations.SmoothStart
