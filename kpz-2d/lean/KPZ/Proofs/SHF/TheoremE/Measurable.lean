module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge

/-!
# Theorem E(a): the polymer of the mollified equation is a random probability measure

Source: `paper-shf/sections/07-polymer.tex:21` and `07:47-58`: Theorem E(a) and Step 3 of its
proof treat `ω ↦ 𝐏^v_T[ω]` as a random variable with values in `𝒫(𝒞)`.

* `measurable_pathLaw_apply`: `ω ↦ 𝐏^I_{s,t}[ω](A)` is measurable for deterministic ends;
* `measurable_mollifiedPolymer`: `ω ↦ 𝐏^v_T[ω]` is measurable for the Giry σ-algebra on
  `ProbabilityMeasure (PathOn 1 (T - 1))` (the instance of Mathlib).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `ω ↦ 𝐏^I_{s,t}[ω](A)` is measurable for deterministic ends. -/
public theorem measurable_pathLaw_apply (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s < t) {I : Set ℝ} (hI : MeasurableSet I) (z : Plane × Plane) {A : Set Path}
    (hA : MeasurableSet A) :
    Measurable fun ω => pathLaw η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω A := by
  obtain ⟨-, hM⟩ := Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst
  have hw : Measurable fun p : Path × Ω => weight η d v ξ (I ∩ Icc s t) p.1 p.2 :=
    (hM (I ∩ Icc s t) (hI.inter measurableSet_Icc)).1
      ((Metric.isBounded_Icc s t).subset inter_subset_right)
  have hmass : Measurable (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z))) :=
    ((hM I hI).2.2 (Measure.dirac z) inferInstance).1
  have h2 : Measurable fun p : Ω × Path => weight η d v ξ (I ∩ Icc s t) p.2 p.1 := by
    have := hw.comp measurable_swap
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using this
  have hf : Measurable fun p : Ω × Path =>
      A.indicator (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X p.1)) p.2 := by
    have : (fun p : Ω × Path =>
        A.indicator (fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X p.1)) p.2) =
        (Prod.snd ⁻¹' A).indicator
          (fun p : Ω × Path => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) p.2 p.1)) := by
      ext p
      by_cases hp : p.2 ∈ A <;> simp [hp]
    rw [this]
    exact h2.ennreal_ofReal.indicator (measurable_snd hA)
  have hPM : Measurable fun ω => pathMeasure η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω A := by
    have hk := hf.lintegral_kernel_prod_right' (κ := bridgeKernel s t ∘ₖ
      Kernel.const Ω (Measure.dirac z))
    convert hk using 2 with ω
    simp only [pathMeasure]
    rw [withDensity_apply _ hA, ← lintegral_indicator hA]
  simp only [pathLaw, Measure.smul_apply, smul_eq_mul]
  exact hmass.inv.mul hPM

theorem coe_toProb_eq {X : Type*} [MeasurableSpace X] (x₀ : X) (μ : Measure X) :
    (toProb x₀ μ : Measure X) =
      open Classical in if IsProbabilityMeasure μ then μ else Measure.dirac x₀ := by
  classical
  by_cases h : IsProbabilityMeasure μ
  · simp only [toProb, h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [toProb, h, ↓reduceDIte, ↓reduceIte]
    rfl

/-- **The polymer of the mollified equation is a random probability measure.** -/
public theorem measurable_mollifiedPolymer (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) : Measurable (mollifiedPolymer η v ξ T) := by
  classical
  set μ : Ω → Measure (PathOn 1 (T - 1)) := fun ω =>
    (pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
      (fun X : Path => X.restrict (Icc 1 (T - 1))) with hμ
  have hres : Measurable fun X : Path => X.restrict (Icc (1 : ℝ) (T - 1)) :=
    (ContinuousMap.continuous_restrict _).measurable
  have hμm : Measurable μ := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    simp only [hμ, Measure.map_apply hres hE]
    exact measurable_pathLaw_apply (Real.exp_pos _) hv.le hξ (by linarith) measurableSet_Icc
      _ (hres hE)
  have hemb := MeasurableEmbedding.subtype_coe
    (ProbabilityMeasure.measurableSet_isProbabilityMeasure (Ω := PathOn 1 (T - 1)))
  refine (hemb.measurable_comp_iff (f := mollifiedPolymer η v ξ T)).1 ?_
  have hm : Measurable fun ω => if IsProbabilityMeasure (μ ω) then μ ω
      else Measure.dirac (ContinuousMap.const (Icc (1 : ℝ) (T - 1)) (0 : Plane)) :=
    Measurable.ite (hμm ProbabilityMeasure.measurableSet_isProbabilityMeasure) hμm
      measurable_const
  convert hm using 1
  funext ω
  exact coe_toProb_eq _ _

end KPZ.SHF.TheoremEProof
