module

public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Gaussian.GaussianTail
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous

/-!
# The lower distribution function of the two-ended height

Use the single-mass case of the normal-score assertion in Step 4 of the proof of Lemma 8.2.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TailsHeight

/-- At positive middle duration the log CDF is finite and concave, and the CDF is continuous. -/
public theorem height_cdf_of_partMax (h : ConcavityTails.partMax.Stmt)
    (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 < v) (hdl : ENNReal.ofReal d ≤ l)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace l → Ω → ℝ) (hξ : IsRegularWhiteNoise l ξ P)
    {s t : ℝ} (hst : s + 2 < t) (x y : Plane) :
    let F := twoEndedHeight η d v ξ s t x y
    (∀ z, P {ω | F ω ≤ z} ≠ 0) ∧
    ConcaveOn ℝ univ (fun z => Real.log (P {ω | F ω ≤ z}).toReal) ∧
    Continuous (fun z => (P {ω | F ω ≤ z}).toReal) := by
  let I := Icc (s + 1) (t - 1)
  have hI : I ⊆ Icc s t := fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvI : 0 < volume (I ∩ Icc s t) := by
    rw [inter_eq_left.mpr hI]
    exact (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith) :
      0 < volume (Icc (s + 1) (t - 1)))
  obtain ⟨_, _, g, hg, he⟩ := h η d v l hd hv hdl Ω P ξ hξ 1 (by decide)
    (fun _ => 0) (fun _ => I) (fun _ => s) (fun _ => t) (fun _ => bridge s t x y)
    (fun _ => by linarith) (fun _ => measurableSet_Icc) (fun _ => hvI) (fun _ => inferInstance)
  let F := twoEndedHeight η d v ξ s t x y
  let M := lawMass η d v ξ I s t (bridge s t x y)
  have hm (ω : Ω) : M ω = twoEndedMass η d v ξ s t x y ω := by
    rw [twoEndedMass, mass, ProbabilityTheory.Kernel.const_apply, lintegral_dirac]
    rfl
  have hae : (fun ω => Real.log (M ω).toReal) =ᵐ[P] F := by
    filter_upwards [(Foundations.twoEndedConvex η d v l hd hv.le hdl Ω P ξ
      hξ.toIsWhiteNoise s t hst.le).1] with ω hω
    rw [hm, hω x y, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hG (z : ℝ) : (P {ω | F ω ≤ z}).toReal = cdf (gaussianReal 0 1) (g z) := by
    have hs : {ω | F ω ≤ z} =ᵐ[P] {ω | Real.log (M ω).toReal ≤ z} := by
      filter_upwards [hae] with ω hω
      simp only [hω]
    rw [measure_congr hs]
    simpa only [ciSup_unique, add_zero, M] using he z
  have hGfun : (fun z => (P {ω | F ω ≤ z}).toReal) = cdf (gaussianReal 0 1) ∘ g :=
    funext hG
  change (∀ z, P {ω | F ω ≤ z} ≠ 0) ∧ _ ∧ _
  refine ⟨fun z hz => ?_, ?_, ?_⟩
  · have hh := (Ehrhard.EhrhardType.standardGaussian_cdf_mem_Ioo (g z)).1
    rw [← hG, hz, ENNReal.toReal_zero] at hh
    exact lt_irrefl _ hh
  · change ConcaveOn ℝ univ (Real.log ∘ (fun z => (P {ω | F ω ≤ z}).toReal))
    rw [hGfun]
    refine ⟨convex_univ, fun z₀ _ z₁ _ a b ha hb hab => ?_⟩
    have hlog : Monotone (fun u => Real.log (cdf (gaussianReal 0 1) u)) := fun u w huw =>
      Real.log_le_log (Ehrhard.EhrhardType.standardGaussian_cdf_mem_Ioo u).1 (monotone_cdf _ huw)
    have hn : ConcaveOn ℝ univ (fun u => Real.log (cdf (gaussianReal 0 1) u)) :=
      Foundations.gaussianTail.2.2
    exact (hn.2 (mem_univ (g z₀)) (mem_univ (g z₁)) ha hb hab).trans
      (hlog (hg.2 (mem_univ _) (mem_univ _) ha hb hab))
  · change Continuous (fun z => (P {ω | F ω ≤ z}).toReal)
    rw [hGfun]
    exact Ehrhard.EhrhardType.continuous_standardGaussian_cdf.comp
      (continuousOn_univ.mp (hg.continuousOn isOpen_univ))

end KPZ.TailsHeight
