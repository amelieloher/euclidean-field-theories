module

public import KPZ.Statements.Sec08.Cuts
public import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Removing the sampled-path normalization

On the bridge with fixed endpoints, multiplying by the full mass cancels the
normalization in the sampled law (the proof of Lemma 8.7).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CutsProof

open Foundations.Measurability

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
  (η : Mollifier) {d v : ℝ} {k : ℕ} (r : Fin (k + 2) → ℝ)

omit [IsProbabilityMeasure P] in
/-- Fixed endpoints reduce the mass to a single bridge integral. -/
public theorem mass_const_bridge {J : Set ℝ} (hJ : J ⊆ Icc (r 0) (r (Fin.last (k + 1))))
    (x y : Plane) (ω : Ω) :
    mass η d v ξ J (r 0) (r (Fin.last (k + 1))) (Kernel.const Ω (Measure.dirac (x, y))) ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge (r 0) (r (Fin.last (k + 1))) x y := by
  rw [mass, Kernel.const_apply, lintegral_dirac, inter_eq_left.2 hJ]

private theorem bridgeKernel_comp_dirac (s t : ℝ) (x y : Plane) :
    bridgeKernel s t ∘ₖ Kernel.const Ω (Measure.dirac (x, y)) =
      Kernel.const Ω (bridge s t x y) := by
  ext ω S hS
  rw [Kernel.comp_apply' _ _ _ hS, Kernel.const_apply, lintegral_dirac, Kernel.const_apply,
    bridgeKernel_apply]

/-- Passing from the normalized sampled law to the unnormalized weighted bridge integral. -/
public theorem lintegral_sampled_cancel (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hst : r 0 + 2 ≤ r (Fin.last (k + 1))) (x y : Plane)
    {T : Ω × Path → ℝ≥0∞} (hT : Measurable T) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ (r 0)
          (r (Fin.last (k + 1))) x y p.1)) * T p
      ∂sampledLaw η d v P ξ (activeTimes r) (r 0) (r (Fin.last (k + 1)))
        (Kernel.const Ω (Measure.dirac (x, y)))) =
      ∫⁻ ω, ∫⁻ X, ENNReal.ofReal (weight η d v ξ (activeTimes r) X ω) * T (ω, X)
        ∂bridge (r 0) (r (Fin.last (k + 1))) x y ∂P := by
  let s := r 0
  let t := r (Fin.last (k + 1))
  let μ := bridge s t x y
  let M := twoEndedMass η d v ξ s t x y
  let F := twoEndedHeight η d v ξ s t x y
  let W (p : Ω × Path) := ENNReal.ofReal (weight η d v ξ (activeTimes r) p.2 p.1)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hc := Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst
  have hI : activeTimes r ∩ Icc s t = activeTimes r :=
    inter_eq_left.2 (activeTimes_subset r)
  have hI' : Icc (s + 1) (t - 1) = activeTimes r := rfl
  have hρ' := measurable_density (ξ := ξ) (I := activeTimes r) η hd hv hl hξ.measurable_uncurry
    measurableSet_Icc s t (Kernel.const Ω (Measure.dirac (x, y))) (G := 1) measurable_one
  have hρ : Measurable fun p : Ω × Path => (M p.1)⁻¹ * W p := by
    simpa only [M, twoEndedMass, mass_eq_pathMass, W, Pi.one_apply, one_mul,
      hI, hI'] using hρ'
  have hFT : Measurable fun p : Ω × Path => ENNReal.ofReal (Real.exp (F p.1)) * T p :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((hc.2.1 x y).comp measurable_fst))).mul hT
  have he : sampledLaw η d v P ξ (activeTimes r) s t (Kernel.const Ω (Measure.dirac (x, y))) =
      (P.prod μ).withDensity (fun p => (M p.1)⁻¹ * W p) := by
    unfold sampledLaw
    rw [bridgeKernel_comp_dirac, Measure.compProd_const, hI]
    simp only [μ, M, W, twoEndedMass, hI']
  change (∫⁻ p, ENNReal.ofReal (Real.exp (F p.1)) * T p
    ∂sampledLaw η d v P ξ (activeTimes r) s t (Kernel.const Ω (Measure.dirac (x, y)))) = _
  rw [he, lintegral_withDensity_eq_lintegral_mul _ hρ hFT, lintegral_prod _ (hρ.mul hFT).aemeasurable]
  refine lintegral_congr_ae (hc.1.mono fun ω hω => ?_)
  refine lintegral_congr fun X => ?_
  have h : M ω = ENNReal.ofReal (Real.exp (F ω)) := hω x y
  have h0 : M ω ≠ 0 := by rw [h]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have ht : M ω ≠ ⊤ := by rw [h]; exact ENNReal.ofReal_ne_top
  change (M ω)⁻¹ * W (ω, X) * (ENNReal.ofReal (Real.exp (F ω)) * T (ω, X)) =
    W (ω, X) * T (ω, X)
  rw [← h, mul_mul_mul_comm, ENNReal.inv_mul_cancel h0 ht, one_mul]

end KPZ.CutsProof
