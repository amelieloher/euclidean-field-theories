module

public import KPZ.Defs.SHF.Kernels
public import KPZ.Proofs.SHF.Polymer.ProductLaw
public import KPZ.Proofs.SHF.Polymer.Chain
import KPZ.Proofs.SHF.Polymer.PiLintegral
import KPZ.Proofs.SHF.LimitPoints.Coordinates
import KPZ.Proofs.Foundations.Measurability
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import Mathlib.Probability.Independence.Integration
import KPZ.Proofs.Common.GaussianKernels
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# The mean of a product of pieces of the mollified flow on disjoint time intervals

Source: `paper-shf/sections/07-polymer.tex:44` (proof of Lemma 7.1): "The mean of the product
measure has, for every `v` …, the density
`p_{t_1-t_0}(x_1-x_0) ∏_{i≥2} p_{t_i-t_{i-1}-ς}(x_i-x_i')`."
The pieces are independent because the kernel of `[s, t]` is a function of the noise during
`[s, t]` (`Foundations.locality`) and the noise is independent on disjoint regions
(`Foundations.noiseIndependence`); each has the mean `p_{t-s}(y-x)` (`Foundations.massMeanOne`).

* `lintegral_prod_transitionKernel`: `E[∏_i 𝒵_{I_i}(z_i)] = ∏_i p_{|I_i|}(y_i - x_i)`;
* `lintegral_piecesMeasure_kernelFlow`: `E[∫ g d(⊗_i 𝒵_{I_i})] = ∫ g d(⊗_i heatMeasure |I_i|)` for
  measurable `g ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF.PolymerProof

variable (η : Mollifier) {d v : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} {r : ℕ}

/-- The kernel `𝒵_{s,t}(x,y) = Π^{[s,t]}_{s,t}(x,y)`. -/
@[expose] public noncomputable def kern (s t : ℝ) (z : Plane × Plane) (ω : Ω) : ℝ≥0∞ :=
  transitionKernel η d v ξ (Icc s t) s t z.1 z.2 ω

theorem measurable_kern (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) : Measurable (fun p : (Plane × Plane) × Ω => kern η (d := d) (v := v) (ξ := ξ)
      s t p.1 p.2) :=
  ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2 (Icc s t)
    measurableSet_Icc).2.1

/-- The mean of the kernel: `E[𝒵_{s,t}(x,y)] = p_{t-s}(y-x)`. -/
theorem lintegral_kern (hξ : IsWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) (z : Plane × Plane) :
    ∫⁻ ω, kern η (d := d) (v := v) (ξ := ξ) s t z ω ∂P =
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) := by
  have hmass := Foundations.massMeanOne η d v ⊤ hd hv le_top Ω P ξ hξ (Icc s t)
    measurableSet_Icc s t hst (Measure.dirac z) inferInstance
  have hmeas := ((Foundations.measurability η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2
    (Icc s t) measurableSet_Icc).2.2 (Measure.dirac z) inferInstance
  have he : ∀ ω, kern η (d := d) (v := v) (ξ := ξ) s t z ω =
      ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) *
        mass η d v ξ (Icc s t) s t (Kernel.const Ω (Measure.dirac z)) ω := by
    intro ω
    simp only [kern, transitionKernel, mass, Kernel.const_apply, lintegral_dirac]
  simp_rw [he]
  rw [lintegral_const_mul _ hmeas.1, hmass.2, mul_one]

/-- The kernel of `[s, t]` is almost surely a function of the noise during `[s, t]`. -/
theorem exists_kern_eq (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v) {s t : ℝ}
    (hst : s < t) (z : Plane × Plane) :
    ∃ g : Ω → ℝ≥0∞, Measurable[noiseSigma ξ (Icc s t ×ˢ univ)] g ∧
      (fun ω => kern η (d := d) (v := v) (ξ := ξ) s t z ω) =ᵐ[P] g := by
  obtain ⟨g, hg, hloc⟩ := Foundations.locality η d v ⊤ hd hv le_top Ω P ξ hξ (Icc s t)
    measurableSet_Icc s t hst (fun _ => univ) (fun _ => isClosed_univ)
  set R : Set (ℝ × Plane) := {p : ℝ × Plane | p.1 ∈ Icc s t ∩ Icc s t ∧
    ∃ b ∈ (fun _ : ℝ => (univ : Set Plane)) p.1, torusNorm ⊤ (p.2 - b) ≤ d / 8} with hR
  have hRsub : R ⊆ Icc s t ×ˢ univ := fun p hp => ⟨hp.1.1, trivial⟩
  have hgz : Measurable[noiseSigma ξ R] (fun ω => g (z, ω)) := by
    let _ : MeasurableSpace Ω := noiseSigma ξ R
    exact hg.comp (measurable_const.prodMk measurable_id)
  refine ⟨fun ω => ENNReal.ofReal (heatKernel (t - s) (z.2 - z.1)) * g (z, ω),
    (hgz.const_mul _).mono (Foundations.Regional.noiseSigma_mono hRsub) le_rfl, ?_⟩
  filter_upwards [hloc (Kernel.const Ω (Measure.dirac z)) inferInstance] with ω hω
  simp only [Kernel.const_apply, lintegral_dirac] at hω
  rw [← hω]
  simp only [kern, transitionKernel, tubeMass, Kernel.const_apply, lintegral_dirac, mem_univ,
    implies_true, ofPred_true, indicator_univ]

omit [MeasurableSpace Ω] in
theorem kernelFlow_eq (s t : ℝ) (ω : Ω) : kernelFlow η d v ξ s t ω =
    (volume : Measure (Plane × Plane)).withDensity
      fun z => kern η (d := d) (v := v) (ξ := ξ) s t z ω := rfl

/-- Disjoint closed time intervals. -/
@[expose] public def DisjointIntervals (I : Fin r → TimeInterval) : Prop :=
  Pairwise fun i j => Disjoint (Icc (I i).1.1 (I i).1.2) (Icc (I j).1.1 (I j).1.2)

/-- **The mean of a product of kernels on disjoint intervals** is the product of the means. -/
public theorem lintegral_prod_kern (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d) (hv : 0 ≤ v)
    {I : Fin r → TimeInterval} (hI : DisjointIntervals I) (z : Fin r → Plane × Plane) :
    ∫⁻ ω, ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω ∂P =
      ∏ i, ENNReal.ofReal (heatKernel ((I i).1.2 - (I i).1.1) ((z i).2 - (z i).1)) := by
  choose g hg hge using fun i => exists_kern_eq η hξ hd hv (I i).2 (z i)
  let S : Fin r → Set (ℝ × Plane) := fun i => Icc (I i).1.1 (I i).1.2 ×ˢ univ
  have hind : iIndep (fun i => noiseSigma ξ (S i)) P := by
    refine Foundations.noiseIndependence ⊤ Ω P ξ hξ.toIsWhiteNoise S fun i j hij => ?_
    have : S i ∩ S j = ∅ := by
      ext p
      simp only [S, mem_inter_iff, mem_prod, mem_univ, and_true, mem_empty_iff_false,
        iff_false, not_and]
      exact fun h1 h2 => Set.disjoint_left.1 (hI hij) h1 h2
    show spaceTimeMeasure ⊤ (S i ∩ S j) = 0
    rw [this, measure_empty]
  have hle : ∀ i, noiseSigma ξ (S i) ≤ (inferInstance : MeasurableSpace Ω) := fun i =>
    Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).mono (hle i) le_rfl
  have hindf : iIndepFun g P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le hind fun i => (hg i).comap_le
  have hae : (fun ω => ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω)
      =ᵐ[P] fun ω => ∏ i, g i ω := by
    filter_upwards [ae_all_iff.2 hge] with ω hω
    exact Finset.prod_congr rfl fun i _ => hω i
  rw [lintegral_congr_ae hae, lintegral_prod_eq_prod_lintegral_of_indepFun _ g hindf hgm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← lintegral_congr_ae (hge i), lintegral_kern η hξ.toIsWhiteNoise hd hv (I i).2]

/-- **The mean of the product of the pieces of the mollified flow** on disjoint intervals:
`E[∫ g d(⊗_i 𝒵_{I_i})] = ∫ g d(⊗_i heatMeasure |I_i|)`. -/
public theorem lintegral_piecesMeasure_kernelFlow (hξ : IsRegularWhiteNoise ⊤ ξ P) (hd : 0 < d)
    (hv : 0 ≤ v) {I : Fin r → TimeInterval} (hI : DisjointIntervals I)
    {g : (Fin r → Plane × Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ∫⁻ z, g z ∂(piecesMeasure (kernelFlow η d v ξ) I ω) ∂P =
      ∫⁻ z, g z ∂(Measure.pi fun i => heatMeasure ((I i).1.2 - (I i).1.1)) := by
  have hkm : ∀ i, Measurable (fun p : (Plane × Plane) × Ω =>
      kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 p.1 p.2) := fun i =>
    measurable_kern η hξ.toIsWhiteNoise hd hv (I i).2
  -- At almost every sample point the pieces are locally finite.
  have hlf : ∀ᵐ ω ∂P, ∀ i, IsLocallyFiniteMeasure (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω) :=
    ae_all_iff.2 fun i => LimitPointsProof.ae_locallyFinite hd hv hξ.toIsWhiteNoise (I i).2
  have hjm : Measurable fun p : Ω × (Fin r → Plane × Plane) =>
      (∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1) * g p.2 := by
    have hcomp : ∀ i, Measurable fun p : Ω × (Fin r → Plane × Plane) =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1 := fun i =>
      (hkm i).comp (f := fun p : Ω × (Fin r → Plane × Plane) => (p.2 i, p.1))
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    exact Measurable.mul (Finset.measurable_prod (f := fun i (p : Ω × (Fin r → Plane × Plane)) =>
      kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1) _ fun i _ => hcomp i)
      (hg.comp measurable_snd)
  have step : ∀ᵐ ω ∂P, ∫⁻ z, g z ∂(piecesMeasure (kernelFlow η d v ξ) I ω) =
      ∫⁻ z, (∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω) * g z
        ∂(Measure.pi fun _ => (volume : Measure (Plane × Plane))) := by
    filter_upwards [hlf] with ω hω
    have hd' : ∀ i, Measurable fun z : Plane × Plane =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 z ω := fun i =>
      (hkm i).comp (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)
    have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity
        fun z => kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 z ω) := fun i => by
      have := hω i
      rw [← kernelFlow_eq]
      infer_instance
    have hpi : piecesMeasure (kernelFlow η d v ξ) I ω =
        (Measure.pi fun _ => (volume : Measure (Plane × Plane))).withDensity
          fun z => ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω :=
      by rw [piecesMeasure]; simp_rw [kernelFlow_eq]; exact pi_withDensity (fun _ => volume) hd'
    have hpm : Measurable fun z : Fin r → Plane × Plane =>
        ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω :=
      Finset.measurable_prod (f := fun i (z : Fin r → Plane × Plane) =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω) _
        fun i _ => (hd' i).comp (measurable_pi_apply i)
    rw [hpi, lintegral_withDensity_eq_lintegral_mul _ hpm hg]
    rfl
  have : SigmaFinite (Measure.pi fun _ : Fin r => (volume : Measure (Plane × Plane))) :=
    @Measure.pi.sigmaFinite _ _ _ _ _ (fun _ => inferInstance)
  rw [lintegral_congr_ae step, lintegral_lintegral_swap hjm.aemeasurable]
  have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity fun z =>
      ENNReal.ofReal (heatKernel ((I i).1.2 - (I i).1.1) (z.2 - z.1))) := fun i =>
    SigmaFinite.withDensity_ofReal _
  have hheat : (Measure.pi fun i => heatMeasure ((I i).1.2 - (I i).1.1)) =
      (Measure.pi fun _ => (volume : Measure (Plane × Plane))).withDensity
        fun z => ∏ i, ENNReal.ofReal (heatKernel ((I i).1.2 - (I i).1.1) ((z i).2 - (z i).1)) :=
    pi_withDensity (fun _ => volume) fun i =>
      (measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst)
  have hhm : Measurable fun z : Fin r → Plane × Plane =>
      ∏ i, ENNReal.ofReal (heatKernel ((I i).1.2 - (I i).1.1) ((z i).2 - (z i).1)) :=
    Finset.measurable_prod (f := fun i (z : Fin r → Plane × Plane) =>
      ENNReal.ofReal (heatKernel ((I i).1.2 - (I i).1.1) ((z i).2 - (z i).1))) _ fun i _ =>
      ((measurable_ofReal_heatKernel _).comp (measurable_snd.sub measurable_fst)).comp
        (measurable_pi_apply i)
  rw [hheat, lintegral_withDensity_eq_lintegral_mul _ hhm hg]
  refine lintegral_congr fun z => ?_
  have hzm : Measurable fun ω : Ω =>
      ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω :=
    Finset.measurable_prod (f := fun i (ω : Ω) =>
      kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω) _ fun i _ =>
      (hkm i).comp (f := fun ω : Ω => (z i, ω)) (measurable_const.prodMk measurable_id)
  rw [lintegral_mul_const _ hzm, lintegral_prod_kern η hξ hd hv hI z]
  rfl

/-- `ω ↦ ∫ g d(⊗_i 𝒵_{I_i}(ω))` is almost everywhere measurable. -/
public theorem aemeasurable_lintegral_piecesMeasure_kernelFlow (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {I : Fin r → TimeInterval}
    {g : (Fin r → Plane × Plane) → ℝ≥0∞} (hg : Measurable g) :
    AEMeasurable (fun ω => ∫⁻ z, g z ∂(piecesMeasure (kernelFlow η d v ξ) I ω)) P := by
  have hkm : ∀ i, Measurable (fun p : (Plane × Plane) × Ω =>
      kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 p.1 p.2) := fun i =>
    measurable_kern η hξ.toIsWhiteNoise hd hv (I i).2
  -- At almost every sample point the pieces are locally finite.
  have hlf : ∀ᵐ ω ∂P, ∀ i, IsLocallyFiniteMeasure (kernelFlow η d v ξ (I i).1.1 (I i).1.2 ω) :=
    ae_all_iff.2 fun i => LimitPointsProof.ae_locallyFinite hd hv hξ.toIsWhiteNoise (I i).2
  have hjm : Measurable fun p : Ω × (Fin r → Plane × Plane) =>
      (∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1) * g p.2 := by
    have hcomp : ∀ i, Measurable fun p : Ω × (Fin r → Plane × Plane) =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1 := fun i =>
      (hkm i).comp (f := fun p : Ω × (Fin r → Plane × Plane) => (p.2 i, p.1))
        (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    exact Measurable.mul (Finset.measurable_prod (f := fun i (p : Ω × (Fin r → Plane × Plane)) =>
      kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (p.2 i) p.1) _ fun i _ => hcomp i)
      (hg.comp measurable_snd)
  have step : ∀ᵐ ω ∂P, ∫⁻ z, g z ∂(piecesMeasure (kernelFlow η d v ξ) I ω) =
      ∫⁻ z, (∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω) * g z
        ∂(Measure.pi fun _ => (volume : Measure (Plane × Plane))) := by
    filter_upwards [hlf] with ω hω
    have hd' : ∀ i, Measurable fun z : Plane × Plane =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 z ω := fun i =>
      (hkm i).comp (f := fun z : Plane × Plane => (z, ω)) (measurable_id.prodMk measurable_const)
    have : ∀ i, SigmaFinite ((volume : Measure (Plane × Plane)).withDensity
        fun z => kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 z ω) := fun i => by
      have := hω i
      rw [← kernelFlow_eq]
      infer_instance
    have hpi : piecesMeasure (kernelFlow η d v ξ) I ω =
        (Measure.pi fun _ => (volume : Measure (Plane × Plane))).withDensity
          fun z => ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω :=
      by rw [piecesMeasure]; simp_rw [kernelFlow_eq]; exact pi_withDensity (fun _ => volume) hd'
    have hpm : Measurable fun z : Fin r → Plane × Plane =>
        ∏ i, kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω :=
      Finset.measurable_prod (f := fun i (z : Fin r → Plane × Plane) =>
        kern η (d := d) (v := v) (ξ := ξ) (I i).1.1 (I i).1.2 (z i) ω) _
        fun i _ => (hd' i).comp (measurable_pi_apply i)
    rw [hpi, lintegral_withDensity_eq_lintegral_mul _ hpm hg]
    rfl
  have : SigmaFinite (Measure.pi fun _ : Fin r => (volume : Measure (Plane × Plane))) :=
    @Measure.pi.sigmaFinite _ _ _ _ _ (fun _ => inferInstance)
  have : SigmaFinite (Measure.pi fun _ : Fin r => (volume : Measure (Plane × Plane))) :=
    @Measure.pi.sigmaFinite _ _ _ _ _ (fun _ => inferInstance)
  exact (hjm.lintegral_prod_right').aemeasurable.congr (step.mono fun ω h => h.symm)

end KPZ.SHF.PolymerProof
