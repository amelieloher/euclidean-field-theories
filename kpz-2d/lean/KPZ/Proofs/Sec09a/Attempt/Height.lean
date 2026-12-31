module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec09a.Tails
import KPZ.Proofs.Sec08.TailsMax
import KPZ.Proofs.Sec09a.Tails
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.EhrhardLimit.Lib.EhrhardType.NormalCDF
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue

/-! The normal-score step in the proof of Lemma 9.14: the conversion from
the single mass to a real height. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.Attempt

private theorem score_data {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v s : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) (hs : 2 < s) :
    let F := twoEndedHeight η d v ξ 0 s 0 0
    ∃ g : ℝ → ℝ, ConcaveOn ℝ univ g ∧
      (∀ z, P.real {ω | F ω ≤ z} = cdf (gaussianReal 0 1) (g z)) ∧
      1 / 2 ≤ P.real {ω | F ω ≤ meanHeight η d v P ξ s} := by
  let I := Icc (0 + 1) (s - 1)
  have hI : I ⊆ Icc 0 s := fun _ hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hvI : 0 < volume (I ∩ Icc 0 s) := by
    rw [inter_eq_left.mpr hI]
    exact (by rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (by linarith) :
      0 < volume (Icc (0 + 1) (s - 1)))
  obtain ⟨_, hmed, g, hg, he⟩ := concavityTails_partMax η d v ⊤ hd hv le_top Ω P ξ hξ 1 (by decide)
    (fun _ => 0) (fun _ => I) (fun _ => 0) (fun _ => s) (fun _ => bridge 0 s (0 : Plane) (0 : Plane))
    (fun _ => by linarith) (fun _ => measurableSet_Icc) (fun _ => hvI) (fun _ => inferInstance)
  let F := twoEndedHeight η d v ξ 0 s 0 0
  let M := lawMass η d v ξ I 0 s (bridge 0 s (0 : Plane) (0 : Plane))
  have hm (ω : Ω) : M ω = twoEndedMass η d v ξ 0 s 0 0 ω := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    rfl
  have hae : (fun ω => Real.log (M ω).toReal) =ᵐ[P] F := by
    filter_upwards [(Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ
      hξ.toIsWhiteNoise 0 s (by linarith)).1] with ω hω
    rw [hm, hω 0 0, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  have hev (z : ℝ) :
      P.real {ω | F ω ≤ z} = (P {ω | Real.log (M ω).toReal ≤ z}).toReal := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hae] with ω hω
    exact congrArg (· ≤ z) hω.symm
  refine ⟨g, hg, fun z => ?_, ?_⟩
  · rw [hev]
    simpa only [ciSup_unique, add_zero, M] using he z
  · rw [hev]
    change 1 / 2 ≤ (P {ω | Real.log (M ω).toReal ≤ ∫ ω', F ω' ∂P}).toReal
    rw [← integral_congr_ae hae]
    simpa only [ciSup_unique, add_zero, M, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
      using ENNReal.toReal_mono (measure_ne_top _ _) hmed

private theorem score_median {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : Measurable F) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ univ g)
    (hcdf : ∀ z, P.real {ω | F ω ≤ z} = cdf (gaussianReal 0 1) (g z))
    {μ : ℝ} (hμ : 1 / 2 ≤ P.real {ω | F ω ≤ μ}) :
    (∃ m ≤ μ, 1 / 2 ≤ P.real {ω | F ω ≤ m} ∧ 1 / 2 ≤ P.real {ω | m ≤ F ω}) ∧
      ∀ z, P.real {ω | z ≤ F ω} = P.real {ω | z < F ω} := by
  let Q := P.map F
  have hQ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance
  have he (z : ℝ) : cdf Q z = P.real {ω | F ω ≤ z} := by
    rw [cdf_eq_real, map_measureReal_apply hF measurableSet_Iic]
    rfl
  have hcont : Continuous (cdf Q : ℝ → ℝ) := by
    rw [show (cdf Q : ℝ → ℝ) = cdf (gaussianReal 0 1) ∘ g from
      funext fun z => (he z).trans (hcdf z)]
    exact Ehrhard.EhrhardType.continuous_standardGaussian_cdf.comp
      (continuousOn_univ.mp (hg.continuousOn isOpen_univ))
  have hatom (z : ℝ) : P {ω | F ω = z} = 0 := by
    change P (F ⁻¹' {z}) = _
    rw [← Measure.map_apply hF (measurableSet_singleton z)]
    change Q {z} = _
    rw [← measure_cdf Q, StieltjesFunction.measure_singleton,
      hcont.continuousAt.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  have htail (z : ℝ) : P.real {ω | z ≤ F ω} = P.real {ω | z < F ω} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    have hz : ∀ᵐ ω ∂P, F ω ≠ z := by
      rw [ae_iff]
      simpa only [not_not] using hatom z
    filter_upwards [hz] with ω hw
    exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hw), le_of_lt⟩
  refine ⟨?_, htail⟩
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot Q).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hm₀ : cdf Q (min a μ) ≤ 1 / 2 := (monotone_cdf Q (min_le_left _ _)).trans ha.le
  obtain ⟨m, hm, hm'⟩ := intermediate_value_Icc (min_le_right a μ) hcont.continuousOn
    ⟨hm₀, (he μ).symm ▸ hμ⟩
  have hf : P.real {ω | F ω ≤ m} = 1 / 2 := (he m).symm.trans hm'
  refine ⟨m, hm.2, hf.ge, ?_⟩
  rw [htail]
  have hcompl : {ω | m < F ω} = {ω | F ω ≤ m}ᶜ := by ext ω; simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hF measurable_const), hf]
  norm_num

/-- Starting from the tail at `γs - 0.13 b`, continue the secant of the normal
score based at the median to `γs + 0.09 b`. -/
public theorem raise_height {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Mollifier} {d v s b L γ : ℝ}
    {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 < v) (hs : 2 < s)
    (hb : 0 < b) (hL : 0 < L)
    (hmean : meanHeight η d v P ξ s ≤ γ - 0.999 * b)
    (hH : Real.exp (-(0.551 * L)) ≤ P.real {ω | γ - 0.13 * b ≤ twoEndedHeight η d v ξ 0 s 0 0 ω})
    (hup : 1 - Real.exp (-(0.551 * L)) ≤ cdf (gaussianReal 0 1) (Real.sqrt (2 * 0.551 * L)))
    (hlow : 2 * Real.exp (-(0.88 * L)) ≤
      1 - cdf (gaussianReal 0 1) (1.26 * Real.sqrt (2 * 0.551 * L))) :
    2 * Real.exp (-(0.88 * L)) ≤ P.real {ω | γ + 0.09 * b < twoEndedHeight η d v ξ 0 s 0 0 ω} := by
  let F := twoEndedHeight η d v ξ 0 s 0 0
  have hF : Measurable F := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top
    Ω P ξ hξ.toIsWhiteNoise 0 s (by linarith)).2.1 0 0
  obtain ⟨g, hg, hcdf, hμ⟩ := score_data hξ hd hv hs
  obtain ⟨⟨m, hm, hml, hmr⟩, htail⟩ := score_median hF hg hcdf hμ
  let H := γ - 0.13 * b
  let z := γ + 0.09 * b
  let u := Real.sqrt (2 * 0.551 * L)
  have hmH : m < H := by dsimp only [H]; linarith only [hm, hmean, hb]
  have hHz : H ≤ z := by dsimp only [H, z]; linarith
  have hp : Real.exp (-(0.551 * L)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hL])
  have hH' : Real.exp (-(0.551 * L)) ≤ P.real {ω | H < F ω} :=
    (htail H) ▸ hH
  have hr := normalScore_partA Ω P F hF g hg hcdf m hml hmr m H z _
    le_rfl hmH hHz (Real.exp_pos _) hp hH' u hup
  have hratio : (z - m) / (H - m) ≤ 1.26 := by
    rw [div_le_iff₀ (sub_pos.mpr hmH)]
    dsimp only [z, H]
    linarith only [hm, hmean, hb]
  have hslope : u * (z - m) / (H - m) ≤ 1.26 * u := by
    rw [mul_div_assoc, mul_comm 1.26 u]
    exact mul_le_mul_of_nonneg_left hratio (Real.sqrt_nonneg _)
  exact hlow.trans ((sub_le_sub_left (monotone_cdf _ hslope) 1).trans hr)

end KPZ.Attempt
