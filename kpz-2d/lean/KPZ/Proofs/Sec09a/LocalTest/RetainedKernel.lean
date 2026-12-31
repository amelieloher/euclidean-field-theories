module

public import KPZ.Proofs.Sec09a.LocalTest.MixtureRatio
public import KPZ.Proofs.Sec09a.LocalTest.TestMomentIdentity
public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.Measurability.Weight
import KPZ.Proofs.Foundations.Measurability.Bridge
import Mathlib.Probability.Kernel.Composition.MapComap

/-!
# The retained law at the ends of the middle half

Step 1 of the proof of Lemma 9.10 identifies both the mass ratio and
the endpoint probabilities using the same exterior Markov kernel.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

open Foundations.Measurability

public theorem timeSlab_compl (a b : ℝ) :
    (timeSlab a b)ᶜ = (Icc a b)ᶜ ×ˢ (univ : Set Plane) := by
  ext p
  simp [timeSlab]

/-- Evaluation at the two cut times. -/
@[expose] public def cutEnds (a b : ℝ) (X : Path) : Plane × Plane := (X a, X b)

public theorem measurable_cutEnds (a b : ℝ) : Measurable (cutEnds a b) :=
  (ContinuousMap.measurable_eval a).prodMk (ContinuousMap.measurable_eval b)

/-- A single exterior kernel gives the ratio mixture and the retained sampled endpoint law. -/
public theorem retained_pair_kernel {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) {I : Set ℝ} (hI : MeasurableSet I)
    {s t₀ : ℝ} (t : ℝ) (hsa : s < t + 1 / 4) (hbt : t + 3 / 4 < t₀)
    (hactive : Icc (t + 1 / 4) (t + 3 / 4) ⊆ I) (ν : Kernel Ω (Plane × Plane)) [IsMarkovKernel ν]
    (hfinite : ∀ᵐ ω ∂P, mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s t₀ ν ω ≠ 0 ∧
      mass η d v ξ (I \ Icc (t + 1 / 4) (t + 3 / 4)) s t₀ ν ω ≠ ⊤) :
    let a := t + 1 / 4
    let b := t + 3 / 4
    let J := I \ Icc a b
    let H := endpointSigma ν ⊔ noiseSigma ξ (timeSlab a b)ᶜ
    ∃ κ : Kernel[H] Ω (Plane × Plane), IsMarkovKernel κ ∧
      (∀ᵐ ω ∂P, @mass η d v l Ω mΩ ξ I s t₀ ν ω / @mass η d v l Ω mΩ ξ J s t₀ ν ω =
        ∫⁻ y, @middleBridgeMass Ω mΩ l η d v ξ t y.1 y.2 ω ∂κ ω) ∧
      ∃ L : @Kernel Ω Path mΩ _, IsMarkovKernel L ∧ @sampledLaw η d v l Ω mΩ P ξ J s t₀ ν = P ⊗ₘ L ∧
        ∀ᵐ ω ∂P, (L ω).map (cutEnds a b) = κ ω := by
  let a := t + 1 / 4
  let b := t + 3 / 4
  let J := I \ Icc a b
  let H := endpointSigma ν ⊔ noiseSigma ξ (timeSlab a b)ᶜ
  let : MeasurableSpace Ω := mΩ
  have hab : a < b := by dsimp [a, b]; linarith
  have hst : s < t₀ := hsa.trans (hab.trans hbt)
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨K, hK, hKae⟩ := exists_retained_ends_kernel hξ η hd hv hdl hI hst
    (a := a) (b := b) ν hfinite
  let e (z : Fin 2 → Plane) := (z 0, z 1)
  have he : Measurable e := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  let κ := K.map e
  have hk : IsMarkovKernel κ := ⟨fun ω => by
    rw [Kernel.map_apply _ he]
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 (hK.isProbabilityMeasure ω)⟩
  have hkapp (ω : Ω) : κ ω = (K ω).map e := Kernel.map_apply _ he _
  have hφ (ω : Ω) : Measurable (fun y : Plane × Plane => middleBridgeMass η d v ξ t y.1 y.2 ω) := by
    have hg : Measurable (fun X => ENNReal.ofReal (weight η d v ξ (Icc a b) X ω)) :=
      ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv hl
        hξ.measurable_uncurry measurableSet_Icc (Metric.isBounded_Icc a b) ω)
    simpa only [bridgeKernel_apply, middleBridgeMass, a, b] using
      Measurable.lintegral_kernel (κ := bridgeKernel a b) hg
  have hR := ratio_middle_mix hξ η hd hv hl hI hsa hab hbt hactive ν
  have hr : ∀ᵐ ω ∂P, mass η d v ξ I s t₀ ν ω / mass η d v ξ J s t₀ ν ω =
      ∫⁻ y, middleBridgeMass η d v ξ t y.1 y.2 ω ∂κ ω := by
    filter_upwards [hR, hKae] with ω hRω hKω
    rw [hkapp, lintegral_map (hφ ω) he, hKω]
    exact hRω
  have hJ : MeasurableSet J := hI.diff measurableSet_Icc
  have hfinite' : ∀ᵐ ω ∂P, pathMass η d v ξ J s t₀ ν 1 ω ≠ 0 ∧
      pathMass η d v ξ J s t₀ ν 1 ω ≠ ⊤ := by
    simpa only [mass_eq_pathMass] using hfinite
  obtain ⟨L, hL, hLae, hlaw⟩ := Foundations.Measurability.exists_fiberKernel η hd hv hl
    hξ.measurable_uncurry hJ s t₀ P ν (G := 1) measurable_one hfinite'
  have hcut : Measurable (fun X : Path => ![X a, X b]) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact ContinuousMap.measurable_eval a
    · exact ContinuousMap.measurable_eval b
  have hpush : ∀ᵐ ω ∂P, (L ω).map (cutEnds a b) = κ ω := by
    filter_upwards [hKae, hLae] with ω hKω hLω
    rw [hkapp, hKω, retainedEnds, Measure.map_map he hcut, hLω]
    simp only [← mass_eq_pathMass, Pi.one_apply, one_mul]
    rfl
  let Goal (m : MeasurableSpace Ω) :=
    ∃ κ : Kernel[m] Ω (Plane × Plane), IsMarkovKernel κ ∧
      (∀ᵐ ω ∂P, @mass η d v l Ω mΩ ξ I s t₀ ν ω / @mass η d v l Ω mΩ ξ J s t₀ ν ω =
        ∫⁻ y, @middleBridgeMass Ω mΩ l η d v ξ t y.1 y.2 ω ∂κ ω) ∧
      ∃ L : @Kernel Ω Path mΩ _, IsMarkovKernel L ∧ @sampledLaw η d v l Ω mΩ P ξ J s t₀ ν = P ⊗ₘ L ∧
        ∀ᵐ ω ∂P, (L ω).map (cutEnds a b) = κ ω
  change Goal H
  have hH : H = MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ ((Icc a b)ᶜ ×ˢ univ) := by
    change endpointSigma ν ⊔ noiseSigma ξ (timeSlab a b)ᶜ = _
    rw [endpointSigma, timeSlab_compl]
  rw [hH]
  exact ⟨κ, hk, hr, L, hL, (sampledLaw_eq_pathSampledLaw P ξ J s t₀ ν).trans hlaw, hpush⟩

end KPZ.LocalTest
