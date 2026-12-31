module

public import KPZ.Statements.Sec09a.Signal
public import KPZ.Statements.Sec08.Removal
import KPZ.Proofs.Sec08.RemovalChange
import KPZ.Proofs.Sec08.RemovalChange.Independence
import KPZ.Proofs.Sec08.RemovalChange.Freezing
import KPZ.Proofs.Foundations.Locality
import KPZ.Proofs.Foundations.Locality.Series
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Removing the middle half in the local test

The independence, retained mass and ratio estimate in Step 1 of the proof of Lemma 9.10.
The ratio moment estimate is used with the event equal to the
entire probability space.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.LocalTest

private theorem retainedMassVersion {Ω : Type} [mΩ : MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsRegularWhiteNoise l ξ P) (η : Mollifier) {d v s t : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hst : s < t)
    {I R : Set ℝ} (hI : MeasurableSet I) (hR : MeasurableSet R) (ν : Kernel Ω (Plane × Plane))
    [IsMarkovKernel ν] :
    ∃ N₀ : Ω → ℝ≥0∞,
      Measurable[endpointSigma ν ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)] N₀ ∧
        mass η d v ξ (I \ R) s t ν =ᵐ[P] N₀ := by
  obtain ⟨g, hg, hmass⟩ :=
    Foundations.locality η d v l hd hv hdl Ω P ξ hξ (I \ R) (hI.diff hR) s t hst
      (fun _ => Set.univ) (fun _ => isClosed_univ)
  have hsub :
      {p : ℝ × Plane | p.1 ∈ (I \ R) ∩ Set.Icc s t ∧
        ∃ b ∈ (Set.univ : Set Plane), torusNorm l (p.2 - b) ≤ d / 8} ⊆ Rᶜ ×ˢ Set.univ :=
    fun p hp => ⟨hp.1.1.2, Set.mem_univ p.2⟩
  let H := endpointSigma ν ⊔ noiseSigma ξ (Rᶜ ×ˢ Set.univ)
  let N₀ := fun ω => ∫⁻ z, g (z, ω) ∂ν ω
  have hνH : Measurable[H] (fun ω => ν ω) := Measurable.of_comap_le le_sup_left
  have hgH : Measurable[H.prod inferInstance] (fun p : Ω × (Plane × Plane) => g (p.2, p.1)) :=
    hg.comp (measurable_snd.prodMk
      (measurable_fst.mono le_rfl ((Foundations.Regional.noiseSigma_mono hsub).trans le_sup_right)))
  have hN₀ : Measurable[H] N₀ :=
    Measurable.lintegral_kernel_prod_right'
      (κ := @Removal.kernelOn Ω (Plane × Plane) mΩ _ H ν hνH) hgH
  refine ⟨N₀, hN₀, ?_⟩
  have heq : @tubeMass η d v l Ω mΩ ξ (I \ R) s t ν (fun _ => Set.univ) =
      @mass η d v l Ω mΩ ξ (I \ R) s t ν := by
    funext ω
    simp only [tubeMass, mass, Set.mem_univ, implies_true, Set.ofPred_true, Set.indicator_univ]
  exact heq ▸ hmass ν inferInstance

public section

/-- Removal of the middle half of the unit interval leaves an exterior-measurable version of the
mass. The removed noise is independent of the exterior and the two ratio moments are bounded. -/
theorem removalData (hRatio : Removal.partRatio.Stmt) (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ B : ℝ, 0 < B ∧
    ∀ (l : ℝ≥0∞), 8 ≤ l →
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
    ∀ (d v : ℝ), TwoSidedWindow Cw d v →
    ∀ (t : ℝ) (I : Set ℝ) (s₀ t₀ : ℝ) (ν : Kernel Ω (Plane × Plane)), IsMarkovKernel ν →
    IsActiveSet I → s₀ < t₀ → Set.Icc t (t + 1) ⊆ Set.Icc s₀ t₀ →
    Indep (endpointSigma ν ⊔ noiseSigma ξ (timeSlab t (t + 1))ᶜ)
      (noiseSigma ξ (timeSlab t (t + 1))) P →
    (∀ᵐ ω ∂P, 0 < mass η d v ξ I s₀ t₀ ν ω ∧ mass η d v ξ I s₀ t₀ ν ω < ⊤) →
    let R := Set.Icc (t + 1 / 4) (t + 3 / 4)
    let H := endpointSigma ν ⊔ noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))ᶜ
    let N := @mass η d v l Ω mΩ ξ (I \ R) s₀ t₀ ν
    let Z := fun ω => @mass η d v l Ω mΩ ξ I s₀ t₀ ν ω / N ω
    Indep H (noiseSigma ξ (timeSlab (t + 1 / 4) (t + 3 / 4))) P ∧
    (∀ᵐ ω ∂P, N ω ≠ 0 ∧ N ω ≠ ⊤) ∧
    (∃ N₀ : Ω → ℝ≥0∞, Measurable[H] N₀ ∧ N =ᵐ[P] N₀) ∧
    (∫⁻ ω, (Z ω ^ (2 : ℝ) + Z ω ^ (-(1 : ℝ))) ∂P) ≤ ENNReal.ofReal B := by
  obtain ⟨B, hB, hRatio⟩ := hRatio η Cw hCw 1 one_pos
  refine ⟨B, hB, ?_⟩
  intro l hl Ω mΩ P _ ξ hξ d v hw t I s₀ t₀ ν hν hI hst hends hind hmass
  let R := Set.Icc (t + 1 / 4) (t + 3 / 4)
  have heq : middleHalf t (t + 1) = R := by
    unfold middleHalf R
    congr 1 <;> ring
  have slab_compl (a b : ℝ) :
      (timeSlab a b)ᶜ = (Set.Icc a b)ᶜ ×ˢ (Set.univ : Set Plane) := by
    ext p
    simp [timeSlab]
  rw [slab_compl] at hind
  have hdl : ENNReal.ofReal d ≤ l := calc
    ENNReal.ofReal d ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hw.d_le_one
    _ ≤ l := by simpa using (le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 8) hl)
  have hR : MeasurableSet R := measurableSet_Icc
  have hsub : R ⊆ Set.Icc t (t + 1) := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hindR := Removal.indep_retained hξ.toIsWhiteNoise ν measurableSet_Icc hR hsub hind
  obtain ⟨J, hJ, rfl⟩ := hI
  have hI : MeasurableSet (⋃₀ (J : Set (Set ℝ))) :=
    MeasurableSet.sUnion J.finite_toSet.countable (fun K hK => (hJ K hK).1.measurableSet)
  have hb : Bornology.IsBounded (⋃₀ (J : Set (Set ℝ))) :=
    (Bornology.isBounded_sUnion J.finite_toSet).2 (fun K hK => (hJ K hK).2)
  have ha : s₀ ≤ t := (hends (Set.left_mem_Icc.2 (by linarith))).1
  have ht : t + 1 ≤ t₀ := (hends (Set.right_mem_Icc.2 (by linarith))).2
  have hM : ∀ᵐ ω ∂P, pathMass η d v ξ (⋃₀ (J : Set (Set ℝ))) s₀ t₀ ν 1 ω ≠ 0 ∧
      pathMass η d v ξ (⋃₀ (J : Set (Set ℝ))) s₀ t₀ ν 1 ω ≠ ⊤ := by
    filter_upwards [hmass] with ω hω
    simpa only [← mass_eq_pathMass] using ⟨hω.1.ne', hω.2.ne⟩
  have hN := removal_massAfter η d v l hw.d_pos hw.v_pos hdl Ω P ξ hξ _ s₀ t₀ hst hI hb
    ν hν t (t + 1) ha (by linarith) ht hind 1 measurable_const hM
  let HJ : {m : MeasurableSpace Ω // m ≤ mΩ} :=
    ⟨endpointSigma ν ⊔ noiseSigma ξ ((Set.Icc t (t + 1))ᶜ ×ˢ Set.univ),
      sup_le ν.measurable.comap_le (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)⟩
  have hratio := hRatio d v hw.toWindow l hl hdl Ω P ξ hξ _ s₀ t₀ hst hI hb ν hν t (t + 1)
    ha (by linarith) ht (by linarith) HJ (Measurable.of_comap_le le_sup_left) le_sup_right
    hind 1 (.inl rfl) hM hN Set.univ MeasurableSet.univ
  simp only [← mass_eq_pathMass, heq, Measure.restrict_univ, measure_univ, mul_one] at hratio
  simp only [← mass_eq_pathMass, heq] at hN
  dsimp only
  rw [slab_compl]
  refine ⟨hindR, hN, ?_, hratio⟩
  exact retainedMassVersion hξ η hw.d_pos hw.v_pos.le hdl hst hI hR ν

private theorem log_sq_ratio {u : ℝ} (hu : 0 < u) : Real.log u ^ 2 ≤ u ^ 2 + 2 * u⁻¹ := by
  by_cases h : 1 ≤ u
  · have h₀ := Real.log_nonneg h
    have h₁ := Real.log_le_sub_one_of_pos hu
    have h₂ : Real.log u ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ h₀ (by linarith) 2
    exact h₂.trans (le_add_of_nonneg_right (by positivity))
  · have h₀ : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu.le (le_of_not_ge h))
    have h₁ := Real.quadratic_le_exp_of_nonneg h₀
    rw [Real.exp_neg, Real.exp_log hu, neg_sq] at h₁
    nlinarith [sq_nonneg u]

/-- The two ratio moments in Step 1 give square integrability of its logarithm. -/
theorem logRatio_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P)
    (hfinite : ∀ᵐ ω ∂P, Z ω ≠ 0 ∧ Z ω ≠ ⊤)
    (hmoment : (∫⁻ ω, (Z ω ^ (2 : ℝ) + Z ω ^ (-(1 : ℝ))) ∂P) < ⊤) :
    MemLp (fun ω => Real.log (Z ω).toReal) 2 P := by
  have hm := Real.measurable_log.comp_aemeasurable (ENNReal.measurable_toReal.comp_aemeasurable hZ)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun ω => sq_nonneg (Real.log (Z ω).toReal))).2 ?_⟩
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.log (Z ω).toReal ^ 2) ≤
      2 * (Z ω ^ (2 : ℝ) + Z ω ^ (-(1 : ℝ))) := by
    filter_upwards [hfinite] with ω ⟨h0, ht⟩
    have hu := ENNReal.toReal_pos h0 ht
    calc
      ENNReal.ofReal (Real.log (Z ω).toReal ^ 2) ≤
          ENNReal.ofReal (2 * ((Z ω).toReal ^ 2 + (Z ω).toReal⁻¹)) :=
        ENNReal.ofReal_le_ofReal (by linarith [log_sq_ratio hu, sq_nonneg (Z ω).toReal])
      _ = 2 * (Z ω ^ (2 : ℝ) + Z ω ^ (-(1 : ℝ))) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_add (by positivity) (by positivity),
          ← Real.rpow_two, ← Real.rpow_neg_one, ← ENNReal.ofReal_rpow_of_pos hu,
          ← ENNReal.ofReal_rpow_of_pos hu, ENNReal.ofReal_toReal ht]
  apply (lintegral_mono_ae hbound).trans_lt
  rw [lintegral_const_mul']
  · exact ENNReal.mul_lt_top (by norm_num) hmoment
  · norm_num

/-- Subtracting the square-integrable log ratio leaves a square-integrable retained log mass. -/
theorem retainedLog_memLp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : Ω → ℝ≥0∞} (hM : ∀ᵐ ω ∂P, M ω ≠ 0 ∧ M ω ≠ ⊤)
    (hN : ∀ᵐ ω ∂P, N ω ≠ 0 ∧ N ω ≠ ⊤)
    (hlogM : MemLp (fun ω => Real.log (M ω).toReal) 2 P)
    (hlogRatio : MemLp (fun ω => Real.log (M ω / N ω).toReal) 2 P) :
    MemLp (fun ω => Real.log (N ω).toReal) 2 P := by
  refine (hlogM.sub hlogRatio).ae_eq ?_
  filter_upwards [hM, hN] with ω ⟨hM0, hMt⟩ ⟨hN0, hNt⟩
  have hm := ENNReal.toReal_pos hM0 hMt
  have hn := ENNReal.toReal_pos hN0 hNt
  simp only [Pi.sub_apply, ENNReal.toReal_div, Real.log_div hm.ne' hn.ne', sub_sub_cancel]

end
end KPZ.LocalTest
