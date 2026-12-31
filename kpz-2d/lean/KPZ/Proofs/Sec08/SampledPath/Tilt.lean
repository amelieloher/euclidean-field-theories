module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Foundations.BridgeTilt
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Sampled path exponential tilt

The tilt identity in the proof of Lemma 8.3: tilting the reference bridge translates the noise
in the numerator of the conditional exponential moment.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.SampledPath

open Foundations

variable {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
  {η : Mollifier} {d v s t : ℝ} {x y : Plane}

private abbrev active (s t : ℝ) : Set ℝ := Set.Icc (s + 1) (t - 1)

private theorem fiber_mass (ω : Ω) :
    twoEndedMass η d v ξ s t x y ω =
      ∫⁻ X, ENNReal.ofReal (weight η d v ξ (active s t ∩ Set.Icc s t) X ω) ∂bridge s t x y := by
  rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]

public theorem sampledPath_fiber (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsWhiteNoise l ξ P) (hst : s + 2 ≤ t) :
    ∃ K : Kernel Ω Path, IsMarkovKernel K ∧
      sampledLaw η d v P ξ (Set.Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac (x,y))) =
        P ⊗ₘ K ∧
      ∀ᵐ ω ∂P, K ω = (bridge s t x y).withDensity (fun X =>
        ENNReal.ofReal (Real.exp (-twoEndedHeight η d v ξ s t x y ω)) *
        ENNReal.ofReal (weight η d v ξ (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) X ω)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let ν := Kernel.const Ω (Measure.dirac (x, y))
  have hM : ∀ᵐ ω ∂P, pathMass η d v ξ (active s t) s t ν 1 ω =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ s t x y ω)) := by
    filter_upwards [(twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s t hst).1] with ω hω
    rw [← mass_eq_pathMass]
    exact hω x y
  have hae : ∀ᵐ ω ∂P, pathMass η d v ξ (active s t) s t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (active s t) s t ν 1 ω ≠ ⊤ := by
    filter_upwards [hM] with ω hω
    rw [hω]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨K, hK, hf, he⟩ := Measurability.exists_fiberKernel η hd hv hl hξ.measurable_uncurry
    measurableSet_Icc s t P ν (G := 1) measurable_const hae
  refine ⟨K, hK, (sampledLaw_eq_pathSampledLaw _ _ _ _ _ _).trans he, ?_⟩
  filter_upwards [hf, hM] with ω hω hMω
  rw [hω, hMω, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  have hc : (bridgeKernel s t ∘ₖ ν) ω = bridge s t x y := by
    dsimp only [ν]
    rw [Kernel.comp_apply, Kernel.const_apply, Measure.dirac_bind (bridgeKernel s t).measurable,
      Measurability.bridgeKernel_apply]
  rw [hc]
  simp only [Pi.one_apply, one_mul]

public theorem sampledPath_tilt (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hξ : IsRegularWhiteNoise l ξ P) (hst : s + 2 ≤ t)
    {K : Kernel Ω Path}
    (hK : ∀ᵐ ω ∂P, K ω = (bridge s t x y).withDensity (fun X =>
        ENNReal.ofReal (Real.exp (-twoEndedHeight η d v ξ s t x y ω)) *
        ENNReal.ofReal (weight η d v ξ (Set.Icc (s + 1) (t - 1) ∩ Set.Icc s t) X ω)))
    (n : ℕ) (r : Fin n → ℝ) (a : Fin n → Plane) (c₀ : ℝ)
    (u : ℝ)
    (hm : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ∂bridge s t x y) = 0)
    (hV : (∫ X, (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ) ^ 2 ∂bridge s t x y) = 1) :
    ∃ ξ' : NoiseSpace l → Ω → ℝ, IsRegularWhiteNoise l ξ' P ∧
      ∀ᵐ ω ∂P, (∫⁻ X, ENNReal.ofReal (Real.exp (u * (c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ))) ∂K ω) =
        ENNReal.ofReal (Real.exp (u ^ 2 / 2 + twoEndedHeight η d v ξ' s t x y ω -
          twoEndedHeight η d v ξ s t x y ω)) := by
  let f : Path → ℝ := fun X => c₀ + ∑ k, ⟪a k, X (r k)⟫_ℝ
  have hfm : Measurable f :=
    measurable_const.add (Finset.measurable_sum _ fun k _ =>
      Measurable.inner measurable_const (ContinuousMap.measurable_eval (r k)))
  have he (X : Path) : u * c₀ + ∑ k, ⟪u • a k, X (r k)⟫_ℝ = u * f X := by
    simp only [f, real_inner_smul_left, Finset.mul_sum, mul_add]
  obtain ⟨κ, _, hκ⟩ := bridgeTilt s t (by linarith) x y n r (fun k => u • a k) (u * c₀)
  simp only [he, integral_const_mul, show (∫ X, f X ∂bridge s t x y) = 0 from hm,
    mul_zero, sub_zero, mul_pow, show (∫ X, f X ^ 2 ∂bridge s t x y) = 1 from hV,
    mul_one] at hκ
  let S := spaceTimeShift l 0 (-κ)
  let ξ' := mapNoise (l' := l) S 1 ξ
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hS := (spaceTimeMaps l hl).1 0 (-κ) (-κ).continuous.measurable
  have hn := mapNoise_isWhiteNoise l l S 1 hS.1 one_ne_zero (by simpa using hS.2)
    Ω P ξ hξ.toIsWhiteNoise
  refine ⟨ξ', hn.2.1 hξ, ?_⟩
  let J := active s t ∩ Set.Icc s t
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hb : Bornology.IsBounded J := (Metric.isBounded_Icc _ _).subset Set.inter_subset_right
  have hw (ω : Ω) (X : Path) :
      weight η d v ξ' J X ω = weight η d v ξ J (X + κ) ω := by
    have H := (weightTransform η d v l hd hv hl Ω ξ J hJ hb (X + κ) ω).1 0 (-κ)
    simpa [ξ', S, show (X + κ).shift 0 (-κ) = X by
      apply ContinuousMap.ext
      intro r
      simp [Path.shift]] using H
  have hshift : Measurable (fun X : Path => X + κ) :=
    (continuous_id.add continuous_const).measurable
  have hmW (ω : Ω) : Measurable fun X => ENNReal.ofReal (weight η d v ξ J X ω) := by
    have H := Measurability.measurable_factor η hd hv hl hξ.toIsWhiteNoise.measurable_uncurry
      (I := active s t) measurableSet_Icc s t (G := 1) measurable_const
    simpa [J, Function.comp_def] using H.comp (measurable_id.prodMk (measurable_const (a := ω)))
  have hmt : Measurable fun X => ENNReal.ofReal (Real.exp (u * f X - u ^ 2 / 2)) :=
    ((hfm.const_mul u).sub_const _).exp.ennreal_ofReal
  have hme : Measurable fun X => ENNReal.ofReal (Real.exp (u * f X)) :=
    (hfm.const_mul u).exp.ennreal_ofReal
  filter_upwards [hK, (twoEndedConvex η d v l hd hv hdl Ω P ξ' hn.1 s t hst).1] with ω hω hω'
  let F := twoEndedHeight η d v ξ s t x y ω
  let F' := twoEndedHeight η d v ξ' s t x y ω
  change (∫⁻ X, ENNReal.ofReal (Real.exp (u * f X)) ∂K ω) =
    ENNReal.ofReal (Real.exp (u ^ 2 / 2 + F' - F))
  have hi : (∫⁻ X, ENNReal.ofReal (Real.exp (u * f X - u ^ 2 / 2)) *
      ENNReal.ofReal (weight η d v ξ J X ω) ∂bridge s t x y) =
      ENNReal.ofReal (Real.exp F') := by
    have H := lintegral_withDensity_eq_lintegral_mul (bridge s t x y) hmt (hmW ω)
    simp only [Pi.mul_apply] at H
    rw [← H, hκ, lintegral_map (hmW ω) hshift]
    simp_rw [← hw ω]
    rw [← fiber_mass, hω' x y]
  rw [hω, lintegral_withDensity_eq_lintegral_mul _ ((hmW ω).const_mul _) hme]
  calc
    _ = ∫⁻ X, ENNReal.ofReal (Real.exp (u ^ 2 / 2 - F)) *
        (ENNReal.ofReal (Real.exp (u * f X - u ^ 2 / 2)) *
          ENNReal.ofReal (weight η d v ξ J X ω)) ∂bridge s t x y := by
      apply lintegral_congr
      intro X
      change (ENNReal.ofReal (Real.exp (-F)) * ENNReal.ofReal (weight η d v ξ J X ω)) *
        ENNReal.ofReal (Real.exp (u * f X)) = _
      rw [mul_right_comm, ← mul_assoc,
        ← ENNReal.ofReal_mul (p := Real.exp (-F)) (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (p := Real.exp (u ^ 2 / 2 - F)) (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 3
      ring
    _ = _ := by
      have h := lintegral_const_mul (μ := bridge s t x y)
        (ENNReal.ofReal (Real.exp (u ^ 2 / 2 - F))) (hmt.mul (hmW ω))
      simp only [Pi.mul_apply] at h
      rw [h, hi, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring

end KPZ.SampledPath
