module

public import KPZ.Statements.SHF.Polymer
import KPZ.Proofs.SHF.Junction.MultiBochner
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded.Convex

/-!
# Theorem E of the SHF paper: the mean of the polymer of the mollified equation

Source: `paper-shf/sections/07-polymer.tex:21` ("The polymer `𝐏^v_T` is the law
`𝐏^{[1,T-1]}_{0,T}[δ_0 ⊗ δ_0]` of (e.G.omega), restricted to the times `[1,T-1]`") and
`07:68`, `07:124`, where the mean `𝐏̄^v_T` is the law of the path `Y` of `K^1_{0,T}(0,0)` under
`P_*` (Definition 8.1 of the companion paper, `sampledLaw`).

* `sampledLaw_snd_eq`: `P_*[Y ∈ A] = E[𝐏^I(A)]` for deterministic ends;
* `mollifiedPolymer_apply_ae`: almost surely `𝐏^v_T(E) = 𝐏^{[1,T-1]}_{0,T}(Y|_{[1,T-1]} ∈ E)`
  (the mass is positive and almost surely finite, so `toProb` is not the Dirac mass);
* `lintegral_mollifiedPolymer`: `E[𝐏^v_T(E)] = P_*[Y|_{[1,T-1]} ∈ E]`;
* `lintegral_mollifiedPolymer_add_compl`: `E[𝐏^v_T(E)] + E[𝐏^v_T(Eᶜ)] = 1`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.TheoremEProof

variable {η : Mollifier} {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

/-- `P_*[Y ∈ A] = E[𝐏^I(A)]` for deterministic ends. -/
public theorem sampledLaw_snd_eq (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) {s t : ℝ}
    (hst : s < t) {I : Set ℝ} (hI : MeasurableSet I) (z : Plane × Plane) {A : Set Path}
    (hA : MeasurableSet A) :
    sampledLaw η d v P ξ I s t (Kernel.const Ω (Measure.dirac z)) (Prod.snd ⁻¹' A) =
      ∫⁻ ω, pathLaw η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω A ∂P := by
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
      (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) p.1)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) p.2 p.1) :=
    (hmass.comp measurable_fst).inv.mul h2.ennreal_ofReal
  unfold sampledLaw
  rw [withDensity_apply _ (measurable_snd hA), ← lintegral_indicator (measurable_snd hA),
    Measure.lintegral_compProd (hf.indicator (measurable_snd hA))]
  refine lintegral_congr fun ω => ?_
  have hwω : Measurable fun X => ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω) := by
    have := hw.comp (measurable_id.prodMk (measurable_const (a := ω)))
    simpa only [Function.comp_def, id] using this.ennreal_ofReal
  have hind : ∀ X : Path, (Prod.snd ⁻¹' A).indicator (fun p : Ω × Path =>
      (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) p.1)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) p.2 p.1)) (ω, X) =
      A.indicator (fun X => (mass η d v ξ I s t (Kernel.const Ω (Measure.dirac z)) ω)⁻¹ *
        ENNReal.ofReal (weight η d v ξ (I ∩ Icc s t) X ω)) X := by
    intro X
    by_cases hX : X ∈ A <;> simp [hX]
  simp_rw [hind]
  rw [lintegral_indicator hA]
  rw [lintegral_const_mul _ hwω, pathLaw, Measure.smul_apply, pathMeasure,
    withDensity_apply _ hA, smul_eq_mul]

/-- The restriction of a path to `[1, T-1]`. -/
@[expose] public noncomputable def restrictPath (T : ℝ) (X : Path) : PathOn 1 (T - 1) :=
  X.restrict (Icc 1 (T - 1))

@[simp] public theorem restrictPath_apply (T : ℝ) (X : Path) (s : Icc (1 : ℝ) (T - 1)) :
    restrictPath T X s = X s := rfl

public theorem continuous_restrictPath (T : ℝ) : Continuous (restrictPath T) :=
  ContinuousMap.continuous_restrict _

/-- `toProb` of a probability measure is itself. -/
theorem toProb_coe {X : Type*} [MeasurableSpace X] {x₀ : X} {μ : Measure X}
    (h : IsProbabilityMeasure μ) : (toProb x₀ μ : Measure X) = μ := by
  simp only [toProb, h, ↓reduceDIte]
  rfl

/-- **The polymer of the mollified equation is the restricted path law**, almost surely. -/
public theorem mollifiedPolymer_apply_ae (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) {E : Set (PathOn 1 (T - 1))} (hE : MeasurableSet E) :
    ∀ᵐ ω ∂P, (mollifiedPolymer η v ξ T ω : Measure _) E =
      pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
        (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω (restrictPath T ⁻¹' E) := by
  have hd : 0 < refCutoff v := Real.exp_pos _
  have hconv := (Foundations.twoEndedConvex η (refCutoff v) v ⊤ hd hv.le le_top Ω P ξ hξ 0 T
    (by linarith)).1
  filter_upwards [hconv] with ω hω
  have hfin : mass η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ ⊤ := by
    have := hω 0 0
    simp only [twoEndedMass, zero_add] at this
    rw [this]
    exact ENNReal.ofReal_ne_top
  have hpos : mass η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω ≠ 0 :=
    ((Foundations.massMeanOne η (refCutoff v) v ⊤ hd hv.le le_top Ω P ξ hξ (Icc 1 (T - 1))
      measurableSet_Icc 0 T (by linarith) (Measure.dirac (0, 0)) inferInstance).1 ω).ne'
  have hprob : IsProbabilityMeasure (pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω) := by
    constructor
    rw [pathLaw, Measure.smul_apply, multi_pathMeasure_univ η hd hv.le ENNReal.zero_lt_top
      hξ.measurable_uncurry measurableSet_Icc, smul_eq_mul, ENNReal.inv_mul_cancel hpos hfin]
  have hmap : IsProbabilityMeasure ((pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
      (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map
        (fun X : Path => X.restrict (Icc 1 (T - 1)))) :=
    inferInstance
  have hcoe : (mollifiedPolymer η v ξ T ω : Measure _) =
      (pathLaw η (refCutoff v) v ξ (Icc 1 (T - 1)) 0 T
        (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))) ω).map (restrictPath T) := by
    rw [mollifiedPolymer, toProb_coe hmap]
    rfl
  rw [hcoe, Measure.map_apply (continuous_restrictPath T).measurable hE]

/-- **The mean of the polymer of the mollified equation** is the law of the restricted path under
`P_*`. -/
public theorem lintegral_mollifiedPolymer (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P) {T : ℝ}
    (hT : 2 ≤ T) {E : Set (PathOn 1 (T - 1))} (hE : MeasurableSet E) :
    ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure _) E ∂P =
      sampledLaw η (refCutoff v) v P ξ (Icc 1 (T - 1)) 0 T
        (Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane))))
        (Prod.snd ⁻¹' (restrictPath T ⁻¹' E)) := by
  rw [lintegral_congr_ae (mollifiedPolymer_apply_ae hv hξ hT hE),
    sampledLaw_snd_eq (d := refCutoff v) (Real.exp_pos _) hv.le hξ (by linarith)
      measurableSet_Icc _ ((continuous_restrictPath T).measurable hE)]

/-- The means of an event and of its complement add up to one. -/
public theorem lintegral_mollifiedPolymer_add_compl (hv : 0 < v) (hξ : IsWhiteNoise ⊤ ξ P)
    {T : ℝ} (hT : 2 ≤ T) {E : Set (PathOn 1 (T - 1))} (hE : MeasurableSet E) :
    ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure _) E ∂P +
        ∫⁻ ω, (mollifiedPolymer η v ξ T ω : Measure _) Eᶜ ∂P = 1 := by
  have hm : MeasurableSet (Prod.snd ⁻¹' (restrictPath T ⁻¹' E) : Set (Ω × Path)) :=
    measurable_snd ((continuous_restrictPath T).measurable hE)
  rw [lintegral_mollifiedPolymer hv hξ hT hE, lintegral_mollifiedPolymer hv hξ hT hE.compl,
    preimage_compl, preimage_compl, measure_add_measure_compl hm]
  have h := lintegral_mollifiedPolymer (η := η) hv hξ hT (E := univ) MeasurableSet.univ
  simp only [preimage_univ, measure_univ, lintegral_const, one_mul] at h
  exact h.symm

end KPZ.SHF.TheoremEProof
