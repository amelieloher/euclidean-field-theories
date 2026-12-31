module

public import KPZ.Proofs.Sec09a.ForecastTwo.Confined
public import KPZ.Statements.Sec08.Association
import KPZ.Proofs.Sec09a.ForecastTwo.Conditional
import KPZ.Proofs.Foundations.Monotone.Representation
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sanity

/-!
# Monotone height and disk tests

The height and its maximum with a frozen threshold, and the confined
mass indicator, are increasing in the middle-third noise as required by
Step 3 of the proof of Lemma 9.11. Disk indicators also have versions using only
the noise on the disk enlarged by the mollifier radius.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace KPZ

private theorem fixed_path_representation {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hab : a < b) (x y : Plane) {G : Path → ℝ≥0∞} (hG : Measurable G) :
    ∃ (e : ℕ → NoiseSpace ⊤) (φ : (ℕ → ℝ) → ℝ≥0∞), Measurable φ ∧
      (∀ z (f : NoiseSpace ⊤), 0 ≤ᵐ[spaceTimeMeasure ⊤] f →
        φ z ≤ φ (fun k => z k + ⟪f, e k⟫_ℝ)) ∧
      pathMass η d v ξ (Icc (a + 1) (b - 1)) a b (Kernel.const Ω (Measure.dirac (x, y))) G
        =ᵐ[P] fun ω => φ fun k => ξ (e k) ω := by
  let κ := Kernel.const Unit (Measure.dirac (x, y))
  have hG' : Measurable (fun p : Unit × Path => G p.2) := hG.comp measurable_snd
  obtain ⟨e, φ, _, hm, hmono, hae⟩ := pathMassRepresentation η d v ⊤ hd hv le_top
    (Icc (a + 1) (b - 1)) a b hab measurableSet_Icc (Metric.isBounded_Icc _ _)
    Unit κ (fun p => G p.2) hG'
  let φ' (z : ℕ → ℝ) := φ ((), z)
  refine ⟨e, φ', hm.comp (measurable_const.prodMk measurable_id), hmono (), ?_⟩
  have H := hae Ω P ξ hξ (fun _ => ()) measurable_const
  unfold Filter.EventuallyEq
  simpa only [pathMass, κ, Kernel.const_apply, lintegral_dirac, φ'] using H

/-- Apply conditional association to the whole free height or its maximum with
an exterior-measurable threshold. -/
public theorem forecastTwo_height_cond {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hab : a + 2 ≤ b) (x y : Plane) {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}) (h𝓗 : noiseSigma ξ Sᶜ ≤ 𝓗.1)
    (hind : Indep 𝓗.1 (noiseSigma ξ S) P) {T : Ω → ℝ → ℝ}
    (hT : Measurable[𝓗.1.prod inferInstance] (Function.uncurry T))
    (hmono : ∀ ω, Monotone (T ω)) :
    IsCondNondecreasingInNoise ξ S 𝓗 P (fun ω => T ω (freeHeight η d v ξ a b x y ω)) := by
  obtain ⟨e, Φ, hΦ, hΦm, hae⟩ := fixed_path_representation hξ (η := η) hd hv
    (by linarith : a < b) x y (G := 1) measurable_const
  rw [← mass_eq_pathMass] at hae
  change twoEndedMass η d v ξ a b x y =ᵐ[P] _ at hae
  have hmass := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise a b hab).1
  have heq : ∀ᵐ ω ∂P, Φ (fun k => ξ (e k) ω) =
      ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ a b x y ω)) := by
    filter_upwards [hae, hmass] with ω he hm
    exact he.symm.trans (hm x y)
  let D : Set ℝ≥0∞ := Ioo 0 ⊤
  have hmem : ∀ᵐ ω ∂P, Φ (fun k => ξ (e k) ω) ∈ D := by
    filter_upwards [heq] with ω hw
    rw [hw]
    exact ⟨ENNReal.ofReal_pos.mpr (Real.exp_pos _), ENNReal.ofReal_lt_top⟩
  let f (z : ℝ≥0∞) := Real.log z.toReal + Real.log (heatKernel (b - a) (y - x))
  let ψ (p : Ω × ℝ≥0∞) := T p.1 (f p.2)
  have hf : Measurable f := (Real.measurable_log.comp ENNReal.measurable_toReal).add_const _
  have hψ : Measurable[𝓗.1.prod inferInstance] ψ := by
    let : MeasurableSpace Ω := 𝓗.1
    exact hT.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  have hψm (ω : Ω) : MonotoneOn (fun z => ψ (ω, z)) D := by
    intro z hz z' hz' hle
    apply hmono
    change f z ≤ f z'
    exact add_le_add_left (Real.log_le_log (ENNReal.toReal_pos hz.1.ne' hz.2.ne)
      (ENNReal.toReal_mono hz'.2.ne hle)) _
  obtain ⟨u, Ψ, hsu, hm, he, hshift⟩ :=
    forecastTwo_cond_representation hξ.toIsWhiteNoise hS 𝓗 h𝓗 hind e Φ hΦ hΦm
      measurableSet_Ioo hmem ψ hψ hψm
  refine ⟨u, Ψ, hsu, hm, ?_, hshift⟩
  have hmid : (fun ω => T ω (freeHeight η d v ξ a b x y ω)) =ᵐ[P]
      fun ω => ψ (ω, Φ fun k => ξ (e k) ω) := by
    filter_upwards [heq] with ω hw
    simp only [ψ, f, hw, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp, freeHeight]
  exact hmid.trans he

/-- Indicator for the confined middle height to exceed its prescribed free level. -/
@[expose] public noncomputable def forecastTwo_diskTest {Ω : Type} [MeasurableSpace Ω]
    (η : Mollifier) (d v : ℝ) (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (x : Plane) (R L : ℝ) (ω : Ω) : ℝ :=
  if ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0))) ≤
    forecastTwo_diskMass η d v ξ a b x R ω then 1 else 0

/-- The confined indicator has a version measured in the enlarged disk. -/
public theorem forecastTwo_diskTest_local {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hab : a < b) (x : Plane) (R L : ℝ) :
    ∃ f : Ω → ℝ, Measurable[noiseSigma ξ {p : ℝ × Plane |
          p.1 ∈ Icc (a + 1) (b - 1) ∩ Icc a b ∧ ‖p.2 - x‖ ≤ R + d / 8}] f ∧
      forecastTwo_diskTest η d v ξ a b x R L =ᵐ[P] f ∧ ∀ ω, f ω = 0 ∨ f ω = 1 := by
  let I := Icc (a + 1) (b - 1)
  obtain ⟨g, _, hmain, hloc⟩ := Foundations.diskMassLocality η d v ⊤ hd hv le_top Ω P ξ hξ
    I measurableSet_Icc a b hab R
  let κ := Kernel.const Ω (Measure.dirac (x, (x, x)))
  let κ' := Kernel.const Ω (Measure.dirac (x, x))
  obtain ⟨g', hm, he⟩ := hloc x
  have H := hmain κ inferInstance
  have H' := he κ' inferInstance
  simp only [κ, κ', Kernel.const_apply, ae_dirac_eq, eventually_pure] at H H'
  let Q := ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0)))
  let f (ω : Ω) : ℝ := if Q ≤ g' ((x, x), ω) then 1 else 0
  refine ⟨f, ?_, ?_, fun ω => by dsimp [f]; split <;> simp⟩
  · rw [show {p : ℝ × Plane | p.1 ∈ I ∩ Icc a b ∧ ‖p.2 - x‖ ≤ R + d / 8} =
        {p : ℝ × Plane | p.1 ∈ I ∩ Icc a b ∧ torusNorm ⊤ (p.2 - x) ≤ R + d / 8} by
      simp only [torusNorm_top]]
    exact measurable_const.ite (measurableSet_le measurable_const (hm.comp
      (measurable_const.prodMk measurable_id))) measurable_const
  · filter_upwards [H, H'] with ω hω hω'
    have hmass : g' ((x, x), ω) = forecastTwo_diskMass η d v ξ a b x R ω := by
      rw [← hω', hω, forecastTwo_diskMass, ← lintegral_indicator (forecastTwo_diskPaths_measurable a b x R)]
      rfl
    simp only [f, forecastTwo_diskTest, hmass, Q]

/-- The confined indicator is conditionally increasing in middle-third noise. -/
public theorem forecastTwo_diskTest_cond {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {η : Mollifier} {d v a b : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hab : a < b) (x : Plane) (R L : ℝ) {S : Set (ℝ × Plane)} (hS : MeasurableSet S)
    (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ}) (h𝓗 : noiseSigma ξ Sᶜ ≤ 𝓗.1)
    (hind : Indep 𝓗.1 (noiseSigma ξ S) P) :
    IsCondNondecreasingInNoise ξ S 𝓗 P (forecastTwo_diskTest η d v ξ a b x R L) := by
  let U := forecastTwo_diskPaths a b x R
  let G := U.indicator (1 : Path → ℝ≥0∞)
  have hU : MeasurableSet U := forecastTwo_diskPaths_measurable a b x R
  have hG : Measurable G := measurable_const.indicator hU
  obtain ⟨e, Φ, hΦ, hΦm, he⟩ := fixed_path_representation hξ (η := η) hd hv hab x x hG
  have heq (ω : Ω) : pathMass η d v ξ (Icc (a + 1) (b - 1)) a b
      (Kernel.const Ω (Measure.dirac (x, x))) G ω = forecastTwo_diskMass η d v ξ a b x R ω := by
    rw [pathMass, Kernel.const_apply, lintegral_dirac, forecastTwo_diskMass, ← lintegral_indicator hU]
    apply lintegral_congr
    intro X
    by_cases h : X ∈ U <;> simp [G, indicator_of_mem, indicator_of_notMem, h]
  let Q := ENNReal.ofReal (Real.exp (L - Real.log (heatKernel (b - a) 0)))
  let ψ (p : Ω × ℝ≥0∞) : ℝ := if Q ≤ p.2 then 1 else 0
  have hm : Measurable[𝓗.1.prod inferInstance] ψ :=
    measurable_const.ite (measurableSet_le measurable_const measurable_snd) measurable_const
  have hmono (ω : Ω) : Monotone (fun z => ψ (ω, z)) := by
    intro z z' hle
    have himp : Q ≤ z → Q ≤ z' := fun h => h.trans hle
    dsimp only [ψ]
    split <;> split <;> simp_all
  obtain ⟨u, Ψ, hu, hm', hψ, hshift⟩ :=
    forecastTwo_cond_representation hξ.toIsWhiteNoise hS 𝓗 h𝓗 hind e Φ hΦ hΦm
      (D := univ) MeasurableSet.univ (ae_of_all _ fun _ => mem_univ _) ψ hm
      (fun ω _ _ _ _ hle => hmono ω hle)
  refine ⟨u, Ψ, hu, hm', ?_, hshift⟩
  have hmid : forecastTwo_diskTest η d v ξ a b x R L =ᵐ[P]
      fun ω => ψ (ω, Φ fun k => ξ (e k) ω) := by
    filter_upwards [he] with ω hw
    simp only [forecastTwo_diskTest, ψ, Q, ← heq, hw]
  exact hmid.trans hψ

end KPZ
