module

import KPZ.Proofs.Common.BridgeSampling
public import KPZ.Statements.Foundations.StationaryRemoval
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Measurable
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Mean
import KPZ.Proofs.Foundations.Measurability.Sampled
import KPZ.Proofs.Foundations.NoiseLaws.NoiseIndependence
import KPZ.Proofs.Foundations.Probability.IndepJoin

/-!
# Change of the sampled law at a stationary start

See Section 8.5, with the future event restriction in the stationary-removal
statement.
-/

open Filter MeasureTheory ProbabilityTheory MeasurableSpace
open scoped ENNReal

namespace KPZ

open Foundations.Measurability Foundations.Regional Removal

@[instance_reducible]
private def aeEvents {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∃ B, MeasurableSet[m] B ∧ A =ᵐ[P] B
  measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m, Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, he⟩
    exact ⟨Bᶜ, hB.compl, he.compl⟩
  measurableSet_iUnion := by
    intro A h
    choose B hB he using h
    exact ⟨⋃ n, B n, MeasurableSet.iUnion hB, Filter.EventuallyEqSet.countable_iUnion he⟩

private theorem indep_of_aeEvents {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {H H' C : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hC : C ≤ mΩ) (hae : H ≤ @aeEvents Ω mΩ P H')
    (hind : Indep H' C P) : Indep H C P := by
  rw [indep_iff_forall_indepSet P]
  intro x y hx hy
  apply (indepSet_iff_measure_inter_eq_mul (hH _ hx) (hC _ hy) P).2
  obtain ⟨z, hz, he⟩ := hae x hx
  have hi : x ∩ y =ᵐ[P] z ∩ y := by
    filter_upwards [he] with ω hω
    exact propext (and_congr_left' (Iff.of_eq hω))
  rw [measure_congr hi, measure_congr he]
  exact (hind.indepSet_of_measurableSet hz hy).measure_inter_eq_mul

private theorem indep_join_factors {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B C H : MeasurableSpace Ω}
    (hB : B ≤ mΩ) (hC : C ≤ mΩ) (hH : H ≤ mΩ)
    (hBC : Indep B C P) (hind : Indep H (B ⊔ C) P) : Indep (B ⊔ H) C P := by
  let _ : MeasurableSpace Ω := mΩ
  have hall := Foundations.indepJoin Ω P B C H hB hC hH hBC hind
  have hh := indep_iSup_of_disjoint
    (show ∀ i : Fin 3, (![B, C, H] : Fin 3 → MeasurableSpace Ω) i ≤ mΩ by
      intro i
      fin_cases i
      exacts [hB, hC, hH])
    hall (S := {0, 2}) (T := {1}) (by simp)
  simpa only [iSup_insert, iSup_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one] using hh

private theorem indep_noise_slabs {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P) (r : ℝ) :
    Indep (noiseSigma ξ (Set.Ioi r ×ˢ Set.univ))
      (noiseSigma ξ (Set.Icc 0 r ×ˢ Set.univ)) P := by
  let slabs : Bool → Set (ℝ × Plane) := fun i =>
    if i then Set.Icc 0 r ×ˢ Set.univ else Set.Ioi r ×ˢ Set.univ
  have hdis : Disjoint (slabs false) (slabs true) :=
    Set.disjoint_left.2 fun p hp hq => (not_lt_of_ge hq.1.2) hp.1
  have hslabs : Pairwise (fun i j => spaceTimeMeasure l (slabs i ∩ slabs j) = 0) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · rw [Set.disjoint_iff_inter_eq_empty.mp hdis, measure_empty]
    · rw [Set.disjoint_iff_inter_eq_empty.mp hdis.symm, measure_empty]
    · exact (hij rfl).elim
  change Indep (noiseSigma ξ (slabs false)) (noiseSigma ξ (slabs true)) P
  exact (Foundations.noiseIndependence l Ω P ξ hξ slabs hslabs).indep (by decide : false ≠ true)

private theorem indep_height_future_of_slab {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {H : MeasurableSpace Ω} (hH : H ≤ mΩ) {r : ℝ} (hr : 0 ≤ r)
    (hind : Indep H (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P) :
    Indep (noiseSigma ξ (Set.Ioi r ×ˢ Set.univ) ⊔ H)
      (noiseSigma ξ (Set.Icc 0 r ×ˢ Set.univ)) P := by
  let B := noiseSigma ξ (Set.Ioi r ×ˢ Set.univ)
  let C := noiseSigma ξ (Set.Icc 0 r ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  have hB : B ≤ mΩ := noiseSigma_le hξ
  have hC : C ≤ mΩ := noiseSigma_le hξ
  have hBC : Indep B C P := indep_noise_slabs hξ r
  have hsubB : Set.Ioi r ×ˢ (Set.univ : Set Plane) ⊆ Set.Ici 0 ×ˢ Set.univ :=
    fun p hp => ⟨hr.trans hp.1.le, hp.2⟩
  have hsubC : Set.Icc 0 r ×ˢ (Set.univ : Set Plane) ⊆ Set.Ici 0 ×ˢ Set.univ :=
    fun p hp => ⟨hp.1.1, hp.2⟩
  have hBle : B ≤ noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ) := noiseSigma_mono hsubB
  have hCle : C ≤ noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ) := noiseSigma_mono hsubC
  have hj : Indep H (B ⊔ C) P := indep_of_indep_of_le_right hind (sup_le hBle hCle)
  exact indep_join_factors hB hC hH hBC hj

private theorem indep_initial_slab {Ω : Type} [mΩ : MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    {H : MeasurableSpace Ω} (hH : H ≤ mΩ) {r : ℝ} (hr : 0 ≤ r) {ν : @Kernel Ω (Plane × Plane) mΩ _}
    {ν' : Ω → Measure (Plane × Plane)} (hν' : Measurable[H] ν')
    (hν : (fun ω => ν ω) =ᵐ[P] ν')
    (hind : Indep H (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P) :
    Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ (Set.Ioi r ×ˢ Set.univ)) (noiseSigma ξ (Set.Icc 0 r ×ˢ Set.univ)) P := by
  let B := noiseSigma ξ (Set.Ioi r ×ˢ Set.univ)
  let C := noiseSigma ξ (Set.Icc 0 r ×ˢ Set.univ)
  let E := MeasurableSpace.comap (fun ω => ν ω) (inferInstance : MeasurableSpace (Measure (Plane × Plane)))
  let _ : MeasurableSpace Ω := mΩ
  have hB : B ≤ mΩ := noiseSigma_le hξ
  have hC : C ≤ mΩ := noiseSigma_le hξ
  have hE : E ≤ mΩ := ν.measurable.comap_le
  have hae : E ⊔ B ≤ aeEvents P (B ⊔ H) := by
    apply sup_le
    · intro A hA
      obtain ⟨S, hS, rfl⟩ := hA
      refine ⟨ν' ⁻¹' S, (le_sup_right : H ≤ B ⊔ H) _ (hν' hS), ?_⟩
      filter_upwards [hν] with ω hω
      exact congrArg (· ∈ S) hω
    · exact fun A hA => ⟨A, (le_sup_left : B ≤ B ⊔ H) _ hA, Filter.EventuallyEq.rfl⟩
  exact indep_of_aeEvents (sup_le hE hB) hC hae (indep_height_future_of_slab hξ hH hr hind)

private theorem indep_stationary_endpoint {Ω : Type} [MeasurableSpace Ω]
    {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsWhiteNoise l ξ P)
    (hl : 0 < l) (hlt : l < ⊤) {u t₀ : ℝ} (hst : 0 < u) (ht₀ : 0 ≤ t₀)
    {H₀ : Ω → Height} (hH₀ : Measurable H₀)
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H₀ ω)) {y : Plane}
    {ν : Kernel Ω (Plane × Plane)}
    (hν₀ : ∀ᵐ ω ∂P, ν ω = (maximiser u (H₀ ω) y).prod (Measure.dirac y))
    (hind : Indep (MeasurableSpace.comap H₀ inferInstance)
      (noiseSigma ξ (Set.Ici 0 ×ˢ Set.univ)) P) :
    Indep (MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔
      noiseSigma ξ (Set.Ioi t₀ ×ˢ Set.univ)) (noiseSigma ξ (Set.Icc 0 t₀ ×ˢ Set.univ)) P := by
  obtain ⟨κ, hκ, hκeq⟩ := Foundations.maximiserMeasurable.2.2.2 u hst l hl hlt y
  let κ' := κ ×ₖ Kernel.const Height (Measure.dirac y)
  have hκ' : Measurable[MeasurableSpace.comap H₀ inferInstance]
      (fun ω => κ' (H₀ ω)) :=
    κ'.measurable.comp (Measurable.of_comap_le le_rfl)
  have hνeq : (fun ω => ν ω) =ᵐ[P] fun ω => κ' (H₀ ω) := by
    filter_upwards [hν₀, hper] with ω hω hp
    rw [hω, show κ' (H₀ ω) = _ from Kernel.prod_apply _ _ _, hκeq _ hp, Kernel.const_apply]
  exact indep_initial_slab hξ hH₀.comap_le ht₀ (ν := ν) hκ' hνeq hind

/-- The stationary sampled-law change for events of the retained future and path. -/
public theorem removal_partStationaryChange : Removal.partStationaryChange.Stmt := by
  intro η d v l hd hv hdl hlt Ω mΩ P _ ξ hξ μ _ H₀ hH₀ hper _ hind t b t₀ ht₀ htt₀ _
    hb y I hI hIt ν hν hν₀ G hG _ _ _ hmass A A' hA' hAA'
  let s : ℝ := 0
  let u := t + b
  have hst : s < u := by dsimp [s, u]; linarith
  let R := Set.Icc 0 t₀
  let H := MeasurableSpace.comap (fun ω => ν ω) inferInstance ⊔ noiseSigma ξ (Set.Ioi t₀ ×ˢ Set.univ)
  let C := noiseSigma ξ (R ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  let K := bridgeKernel s u ∘ₖ ν
  let M := pathMass η d v ξ I s u ν G
  let N := pathMass η d v ξ (I \ R) s u ν G
  have hMfin : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤ :=
    hmass.mono fun _ h => ⟨h.1, h.2.1⟩
  have hR : MeasurableSet R := measurableSet_Icc
  have hIR : MeasurableSet (I \ R) := hI.diff hR
  have hνH : Measurable[H] (fun ω => ν ω) := Measurable.of_comap_le le_sup_left
  have hH : H ≤ mΩ := sup_le ν.measurable.comap_le (noiseSigma_le hξ.toIsWhiteNoise)
  have hC : C ≤ mΩ := noiseSigma_le hξ.toIsWhiteNoise
  have hK : Measurable[H] (fun ω => K ω) := KPZ.measurable_bridgeKernel_comp ν s u hνH
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  have hind' : Indep H C P := indep_stationary_endpoint hξ.toIsWhiteNoise
    hl hlt hst ht₀.le hH₀ hper hν₀ hind
  obtain ⟨w₁, hw₁, -, he₁⟩ := slab_version hξ η hd hv hdl hst hIR
    (R := Set.Ioi t₀) (fun r hx => by
      have hnonneg : 0 ≤ r := (hIt hx.1.1).1
      exact lt_of_not_ge fun h => hx.1.2 ⟨hnonneg, h⟩) ν
  obtain ⟨w₂, hw₂, hp₂, he₂⟩ := slab_version hξ η hd hv hdl hst (hI.inter hR)
    (R := R) (fun _ hx => hx.1.2) ν
  have hM : Measurable M := measurable_pathMass η hd hv hl hξ.measurable_uncurry hI s u ν hG
  have hN : Measurable N := measurable_pathMass η hd hv hl hξ.measurable_uncurry hIR s u ν hG
  let f₁ : Ω × Path → ℝ≥0∞ := fun p => G p.2 * w₁ (p.2, p.1)
  have hf₁ : Measurable[H.prod inferInstance] f₁ :=
    (hG.comp measurable_snd).mul
      (hw₁.comp (measurable_snd.prodMk (measurable_fst.mono le_rfl le_sup_right)))
  let N' : Ω → ℝ≥0∞ := fun ω => ∫⁻ X, f₁ (ω, X) ∂K ω
  have hN' : Measurable[H] N' :=
    Measurable.lintegral_kernel_prod_right' (κ := @kernelOn Ω Path mΩ _ H K hK) hf₁
  have heN : N =ᵐ[P] N' := by
    filter_upwards [he₁] with ω hω
    change pathMass η d v ξ (I \ R) s u ν G ω = N' ω
    rw [pathMass_eq_lintegral_comp η ξ (I \ R) s u ν (G := G)
      (KPZ.measurable_weight_section hξ.measurable_uncurry η hd hv hl hIR s u hG) ω]
    exact lintegral_congr_ae (hω.mono fun X hx => by dsimp [N', f₁]; rw [hx])
  let f : Ω × Path → ℝ≥0∞ := fun p => (N' p.1)⁻¹ * f₁ p
  have hf : Measurable[H.prod inferInstance] f := (hN'.comp measurable_fst).inv.mul hf₁
  have hAamb : MeasurableSet A' := KPZ.prod_mono_left hH _ hA'
  have hmean (X : Path) : (∫⁻ ω, w₂ (X, ω) ∂P) = 1 :=
    (lintegral_congr_ae (hp₂ X)).trans (lintegral_weight η hd hv hdl hξ.toIsWhiteNoise
      ((hI.inter hR).inter measurableSet_Icc)
      ((Metric.isBounded_Icc s u).subset Set.inter_subset_right).measure_lt_top X)
  have hfreeze :
      (∫⁻ p in A', f p * w₂ (p.2, p.1) ∂(P ⊗ₘ K)) =
        ∫⁻ p in A', f p ∂(P ⊗ₘ K) := by
    have he : A'.indicator (fun p => f p * w₂ (p.2, p.1)) =
        fun p => A'.indicator f p * w₂ (p.2, p.1) := by
      funext p
      by_cases hp : p ∈ A' <;> simp [hp]
    rw [← lintegral_indicator hAamb, ← lintegral_indicator hAamb f, he]
    exact KPZ.lintegral_compProd_mul_of_indep hH hC hind' K hK (hf.indicator hA') hw₂ hmean
  have hcut : (fun p : Ω × Path => (N p.1)⁻¹ *
        (G p.2 * ENNReal.ofReal (weight η d v ξ ((I \ R) ∩ Set.Icc s u) p.2 p.1))) =ᵐ[P ⊗ₘ K] f := by
    apply KPZ.ae_eq_compProd K (measurable_density η hd hv hl hξ.measurable_uncurry hIR s u ν hG)
      (hf.mono (KPZ.prod_mono_left hH) le_rfl)
    filter_upwards [heN, he₁] with ω hω hwω
    exact hwω.mono fun X hx => by dsimp only [f, f₁]; rw [← hω, hx]
  have hfull : (fun p : Ω × Path => (N p.1)⁻¹ *
        (G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s u) p.2 p.1))) =ᵐ[P ⊗ₘ K]
        fun p => f p * w₂ (p.2, p.1) := by
    apply KPZ.ae_eq_compProd K
      (((hN.comp measurable_fst).inv).mul
        ((measurable_factor η hd hv hl hξ.measurable_uncurry hI s u hG).comp measurable_swap))
      ((hf.mono (KPZ.prod_mono_left hH) le_rfl).mul
        ((hw₂.mono (KPZ.prod_mono_right hC) le_rfl).comp measurable_swap))
    filter_upwards [heN, he₁, he₂, weight_split hξ η hd hv hl hst hI hR ν]
      with ω hω h₁ h₂ hs
    filter_upwards [h₁, h₂, hs] with X hx₁ hx₂ hx
    change (N ω)⁻¹ * (G X * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s u) X ω)) =
      (N' ω)⁻¹ * (G X * w₁ (X, ω)) * w₂ (X, ω)
    rw [← hω, hx₁, hx₂, hx]
    ring
  unfold pathSampledLaw
  rw [measure_congr ((withDensity_absolutelyContinuous _ _).ae_eq hAA'),
    Measure.restrict_congr_set ((withDensity_absolutelyContinuous _ _).ae_eq hAA'),
    withDensity_apply _ hAamb]
  have hwfull : Measurable (fun p : Ω × Path =>
      G p.2 * ENNReal.ofReal (weight η d v ξ (I ∩ Set.Icc s u) p.2 p.1)) :=
    (measurable_factor η hd hv hl hξ.measurable_uncurry hI s u hG).comp measurable_swap
  rw [KPZ.setLIntegral_mass_ratio (K := K) hM hN hMfin hwfull hAamb]
  exact (lintegral_congr_ae (ae_restrict_of_ae hcut)).trans
    (hfreeze.symm.trans (lintegral_congr_ae (ae_restrict_of_ae hfull)).symm)

end KPZ
