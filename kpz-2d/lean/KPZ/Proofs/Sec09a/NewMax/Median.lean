module

public import KPZ.Statements.Sec08.Tails
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue

/-!
# A median of the height `𝔉_s` and its position

Auxiliary file of Lemma 9.9. For `s > 2` let `F = 𝔉_s`. The
single-mass case of `ConcavityTails.partMax` gives a concave `g` with `P[F ≤ z] = 𝒩(g z)`
(Step 4 of the proof of Lemma 8.2, "the normal score"); the height is the logarithm of the mass
almost surely (`Foundations.TwoEndedConvex`). From this we construct a median `m` with `m ≤ E[F]`
(`P[F ≤ E F] ≥ 1/2`, and the distribution function is continuous), and Chebyshev's inequality gives
`E[F] - 2 sd[F] ≤ m` for every median.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.NewMax

/-- The normal score of `𝔉_s` is concave and the distribution function of `𝔉_s` is `𝒩 ∘ g`; the
median is at most the mean. -/
public theorem normalScore_and_median_le_mean (h : ConcavityTails.partMax.Stmt)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 < v)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (hξ : IsRegularWhiteNoise ⊤ ξ P) {s : ℝ} (hs : 2 < s) :
    ∃ g : ℝ → ℝ, ConcaveOn ℝ univ g ∧
      (∀ z, P.real {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ≤ z} = cdf (gaussianReal 0 1) (g z)) ∧
      1 / 2 ≤ P.real {ω | twoEndedHeight η d v ξ 0 s 0 0 ω ≤
        ∫ ω', twoEndedHeight η d v ξ 0 s 0 0 ω' ∂P} := by
  let I := Icc (0 + 1) (s - 1)
  have hI : I ⊆ Icc 0 s := fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvI : 0 < volume (I ∩ Icc 0 s) := by
    rw [inter_eq_left.mpr hI]
    exact (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith) :
      0 < volume (Icc (0 + 1) (s - 1)))
  obtain ⟨_, hmed, g, hg, he⟩ := h η d v ⊤ hd hv le_top Ω P ξ hξ 1 (by decide)
    (fun _ => 0) (fun _ => I) (fun _ => 0) (fun _ => s) (fun _ => bridge 0 s (0 : Plane) (0 : Plane))
    (fun _ => by linarith) (fun _ => measurableSet_Icc) (fun _ => hvI) (fun _ => inferInstance)
  let F := twoEndedHeight η d v ξ 0 s 0 0
  let M := lawMass η d v ξ I 0 s (bridge 0 s (0 : Plane) (0 : Plane))
  have hm (ω : Ω) : M ω = twoEndedMass η d v ξ 0 s 0 0 ω := by
    rw [twoEndedMass, mass, ProbabilityTheory.Kernel.const_apply, lintegral_dirac]
    rfl
  have hae : (fun ω => Real.log (M ω).toReal) =ᵐ[P] F := by
    filter_upwards [(Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 s (by linarith)).1] with ω hω
    rw [hm, hω 0 0, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hV (ω : Ω) : (⨆ i : Fin 1, (Real.log (M ω).toReal + (fun _ => (0 : ℝ)) i)) =
      Real.log (M ω).toReal := by simp
  have hint : ∫ ω', (⨆ i : Fin 1, (Real.log (M ω').toReal + (fun _ => (0 : ℝ)) i)) ∂P =
      ∫ ω, F ω ∂P := by
    simp only [hV]
    exact integral_congr_ae hae
  refine ⟨g, hg, fun z => ?_, ?_⟩
  · have hs : {ω | F ω ≤ z} =ᵐ[P] {ω | Real.log (M ω).toReal ≤ z} := by
      filter_upwards [hae] with ω hω
      simp only [hω]
    rw [Measure.real, measure_congr hs]
    simpa only [hV, M] using he z
  · have hs : {ω | F ω ≤ ∫ ω', F ω' ∂P} =ᵐ[P]
        {ω | (⨆ i : Fin 1, (Real.log (M ω).toReal + (fun _ => (0 : ℝ)) i)) ≤
          ∫ ω', (⨆ i : Fin 1, (Real.log (M ω').toReal + (fun _ => (0 : ℝ)) i)) ∂P} := by
      filter_upwards [hae] with ω hω
      simp only [hV]
      rw [integral_congr_ae hae, hω]
    rw [Measure.real, measure_congr hs]
    have := ENNReal.toReal_mono (by simp) hmed
    simpa [hV, M] using this

/-- A median not above a point `b` with `P[Y ≤ b] ≥ 1/2`, when the distribution function is
continuous (it is `𝒩 ∘ g` with `g` concave). -/
public theorem exists_median_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : Measurable Y) {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ z, P.real {ω | Y ω ≤ z} = cdf (gaussianReal 0 1) (g z)) {b : ℝ}
    (hb : 1 / 2 ≤ P.real {ω | Y ω ≤ b}) :
    ∃ m : ℝ, m ≤ b ∧ 1 / 2 ≤ P.real {ω | Y ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ Y ω} := by
  set f : ℝ → ℝ := fun z => P.real {ω | Y ω ≤ z} with hf
  have hfc : Continuous f := by
    have : f = cdf (gaussianReal 0 1) ∘ g := funext hcdf
    rw [this]
    exact Ehrhard.EhrhardType.continuous_standardGaussian_cdf.comp
      (continuousOn_univ.mp (hg.continuousOn isOpen_univ))
  have hfm : Monotone f := fun a b hab => measureReal_mono (fun ω (h : Y ω ≤ a) => h.trans hab)
  have hlim : Tendsto f atBot (nhds 0) := by
    have h0 := tendsto_cdf_atBot (P.map Y)
    have : f = cdf (P.map Y) := by
      funext z
      rw [cdf_eq_real, map_measureReal_apply hY measurableSet_Iic]
      rfl
    rw [this]
    exact h0
  obtain ⟨a, ha⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hab : min a b ≤ b := min_le_right _ _
  have hfa : f (min a b) ≤ 1 / 2 := (hfm (min_le_left _ _)).trans ha.le
  obtain ⟨m, hm, hfm'⟩ := intermediate_value_Icc hab hfc.continuousOn ⟨hfa, hb⟩
  have hY' : f m = 1 / 2 := by
    exact hfm'
  refine ⟨m, hm.2, hY'.ge, ?_⟩
  have hmeas : MeasurableSet {ω | Y ω < m} := measurableSet_lt hY measurable_const
  have hc : {ω | m ≤ Y ω} = {ω | Y ω < m}ᶜ := by
    ext ω; simp
  rw [hc, probReal_compl_eq_one_sub hmeas]
  have : P.real {ω | Y ω < m} ≤ f m := measureReal_mono (fun ω (h : Y ω < m) => h.le)
  linarith

end KPZ.NewMax
